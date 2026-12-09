"""Audit recall/precision on planted problems. Requires the Lean toolchain."""

import json
import shutil
from pathlib import Path

import pytest

from theoremmap.audit import audit, load_graph
from theoremmap.cli import extract, lake

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "fixtures"

pytestmark = pytest.mark.skipif(not Path(lake()).exists(), reason="Lean (elan) not installed")


@pytest.fixture(scope="module")
def report(tmp_path_factory):
    import subprocess
    subprocess.run([lake(), "build"], cwd=FIXTURES, check=True, capture_output=True)
    out = tmp_path_factory.mktemp("g") / "fixtures.json"
    extract(FIXTURES, "Fixtures", out)
    return audit(load_graph(out))


def test_every_declaration_has_exactly_the_expected_flags(report):
    expected = json.loads((FIXTURES / "expected.json").read_text())
    assert set(report.nodes) == set(expected), "extractor emitted unexpected or missing declarations"
    wrong = {n: (sorted(report.flags[n]), sorted(e)) for n, e in expected.items() if report.flags[n] != set(e)}
    assert not wrong, f"(got, expected): {wrong}"


def test_aux_declarations_are_folded(report):
    assert not any("match_" in n or "_proof_" in n or "_unsafe_rec" in n for n in report.nodes)


def test_sorry_blast_radius(report):
    # inherits_sorry uses planted_sorry and nothing uses inherits_sorry.
    assert report.graph.downstream("planted_sorry") == {"inherits_sorry"}


def test_numerals_print_with_their_type(report):
    # Without pp.numericTypes, `x ^ ((1:ℝ)/2)` and `x ^ (1/2 : ℕ)` print the
    # same, and a judge reading the statement cannot tell them apart.
    assert report.nodes["clean_pow"]["type"] == "(2 : Nat) ^ (8 : Nat) = (256 : Nat)"
