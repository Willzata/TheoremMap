"""Every `run_*` handler that `main` dispatches to must exist."""

import ast
from pathlib import Path

import theoremmap.cli as cli


def test_dispatch_targets_exist():
    tree = ast.parse(Path(cli.__file__).read_text())
    main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    called = {c.func.id for c in ast.walk(main) if isinstance(c, ast.Call) and isinstance(c.func, ast.Name)}
    handlers = {n for n in called if n.startswith("run_")}
    assert handlers, "no handlers found"
    missing = [h for h in handlers if not hasattr(cli, h)]
    assert not missing, missing
