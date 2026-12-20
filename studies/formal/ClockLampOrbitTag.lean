import Formal.ClockLampOrbitPatch

/-!
Collapse the five code entries to their common mean, 12/5.
All other entries remain distinct integers. Thus the only new
coincidences are exactly the five coordinates of interest.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate

def tag (i : Fin 28) := tone i + patch (fun k => 12/5 - tone (idx2 k)) i

theorem fits : Compatible levels tag := by
  have c : ∑ k, (12/5 - tone (idx2 k)) = 0 := by
    have d := traces.2.2.1
    simp only [Function.comp_apply] at d
    rw [sum_sub_distrib,d]
    norm_num
  intro z h
  simp only [tag,mul_add,sum_add_distrib,match_levels z h,allowed _ c z h,zero_add]

theorem together (k : Fin 5) : tag (idx2 k) = 12/5 := by
  rw [tag,at_band,add_sub_cancel]

theorem away (i : Fin 28) (d : i ∉ Set.range idx2) : tag i = (code i:ℝ) := by
  rw [tag,outside _ _ d,add_zero]
  rfl

theorem apart (i : Fin 28) (d : i ∉ Set.range idx2) : tag i ≠ 12/5 := by
  rw [away i d]
  intro h
  have e : code i * 5 = 12 := by exact_mod_cast (eq_div_iff (by norm_num : (5:ℝ) ≠ 0)).mp h
  omega

theorem unique (i j : Fin 28) (e : i ≠ j) (h : tag i = tag j) :
    i ∈ Set.range idx2 ∧ j ∈ Set.range idx2 := by
  by_cases d : i ∈ Set.range idx2
  · refine ⟨d,?_⟩
    obtain ⟨k,rfl⟩ := d
    by_contra g
    exact apart j g (h.symm.trans (together k))
  by_cases g : j ∈ Set.range idx2
  · obtain ⟨l,rfl⟩ := g
    exact (apart i d (h.trans (together l))).elim
  rw [away i d,away j g] at h
  exact ((separated i j e).1 (Int.cast_injective h)).elim

end ClockNetwork.LampOrbit
