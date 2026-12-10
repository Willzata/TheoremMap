import PrimeNumberTheoremAnd.ZetaBounds
import StrongPNT.PNT3_RiemannZeta
open Complex Topology Filter Interval Set Asymptotics

local notation (name := riemannzeta1) "ζ" => riemannZeta
local notation (name := derivriemannzeta1) "ζ'" => deriv riemannZeta

lemma Z0bound_aux :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -(ζ' / ζ) ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := by
  have h_t : Tendsto (fun δ : ℝ => (1 : ℂ) + δ) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ => (1 : ℂ) + δ) (𝓝 0) (𝓝 (1 + ((0 : ℝ) : ℂ))) :=
        (continuous_const.add continuous_ofReal).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d hd
      simpa using hd.ne'
  refine (riemannZetaLogDerivResidueBigO.comp_tendsto h_t).congr'
    (Eventually.of_forall fun d => ?_) (Eventually.of_forall fun _ => by simp)
  simp [neg_div]


lemma Z0bound :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (fun (delta : ℝ) => -logDerivZeta ((1 : ℂ) + delta) - (1 / (delta : ℂ))) (fun _ => (1 : ℂ)) := Z0bound_aux
