import TorusInterpolation

/-! # Any fixed positive exponent strictly below one -/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

private theorem exponent_le_aux {u v x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1)
    (hv : 0 < v) (hu : v ≤ u) : x ^ u ≤ x ^ v := by
  rcases hx.eq_or_lt with he|hx
  · subst x
    rw [Real.zero_rpow (hv.trans_le hu).ne', Real.zero_rpow hv.ne']
  exact Real.rpow_le_rpow_of_exponent_ge hx h hu

/-- No smallness or strict positivity of the scale y is required.
The interpolation constant may depend on the exponent and derivative. -/
theorem interpolate_exponent (A : ι → R) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hm : ∀ js : List (Fin 3), ∃ C : ℝ, ∀ i x, |eval x (Contact.partials js (A i))| ≤ C)
    (hl : ∃ C : ℝ, ∀ i, avg (A i * A i) ≤ C * y i ^ 2)
    (js : List (Fin 3)) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, |eval x (Contact.partials js (A i))| ≤ C * y i ^ β := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hβ') (show (1/2:ℝ) < 1 by norm_num)
  have hge : β ≤ exponent n := by unfold exponent; linarith
  obtain ⟨B,hB,hg⟩ := interpolate_dyadic A y hy n js (fun ks _ => hm ks) hl
  obtain ⟨K,hK⟩ := hm js
  have hp : 0 ≤ max B K := le_max_of_le_left hB
  refine ⟨max B K,hp,fun i x => ?_⟩
  rcases le_total (y i) 1 with hi|hi
  · exact (hg i x).trans (mul_le_mul (le_max_left _ _)
      (exponent_le_aux (hy i) hi hβ hge) (Real.rpow_nonneg (hy i) _) hp)
  · exact (hK i x).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right hp (Real.one_le_rpow hi hβ.le)))

#print axioms interpolate_exponent

end ADM.Quantum.TorusInterpolation
