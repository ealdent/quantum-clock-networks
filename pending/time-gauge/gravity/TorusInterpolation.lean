import TorusInterpolationPoint

/-! # Uniform interpolation on families of smooth real fields on the three-torus -/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

private theorem common (g : Word → ι → ℝ) (ws : List Word)
    (hm : ∀ w ∈ ws, ∃ C : ℝ, ∀ i, g w i ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ ws, ∀ i, g w i ≤ B := by
  induction ws with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons w ws ih =>
    obtain ⟨C,hC⟩ := hm w (by simp)
    obtain ⟨B,hB,hg⟩ := ih (fun v hv => hm v (List.mem_cons_of_mem w hv))
    refine ⟨max B C, le_max_of_le_left hB, ?_⟩
    intro v hv i
    rcases List.mem_cons.mp hv with rfl|h
    · exact le_max_of_le_right (hC i)
    · exact le_max_of_le_left (hg v h i)

/-- Quantified finite-order version. The exponent is 1 − 2⁻ⁿ. -/
theorem interpolate_dyadic (A : ι → R) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (n : ℕ) (js : Word)
    (hm : ∀ ks : Word, ks.length ≤ 2^n * (js.length + 3) →
      ∃ C : ℝ, ∀ i x, |eval x (Contact.partials ks (A i))| ≤ C)
    (hl : ∃ C : ℝ, ∀ i, avg (A i * A i) ≤ C * y i ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, |eval x (Contact.partials js (A i))| ≤ C * y i ^ exponent n := by
  obtain ⟨B,hB,hg⟩ := common
    (fun w i => avg ((Contact.partials (doubled n (w ++ js)) (A i))^2)) words (by
      intro w hw
      obtain ⟨C,hC⟩ := hm _ (max_order n js hw)
      exact ⟨C^2,fun i => bounded_mean (hC i)⟩)
  obtain ⟨K,hK⟩ := hl
  refine ⟨Real.sqrt (traceConstant * (words.length * max B K)), Real.sqrt_nonneg _, ?_⟩
  intro i x
  apply point n js (A i) (le_max_of_le_left hB) (hy i) _ _ x
  · rw [pow_two (A i)]
    exact (hK i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · exact fun w hw => le_max_of_le_left (hg w hw i)

/-- The three-quarters estimate uses derivatives up to order 4*(js.length+3). -/
theorem interpolate (A : ι → R) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hm : ∀ js : List (Fin 3), ∃ C : ℝ, ∀ i x, |eval x (Contact.partials js (A i))| ≤ C)
    (hl : ∃ C : ℝ, ∀ i, avg (A i * A i) ≤ C * y i ^ 2)
    (js : List (Fin 3)) :
    ∃ C : ℝ, ∀ i x, |eval x (Contact.partials js (A i))| ≤ C * y i ^ (3 / 4 : ℝ) := by
  obtain ⟨C,_,hC⟩ := interpolate_dyadic A y hy 2 js (fun ks _ => hm ks) hl
  rw [show exponent 2 = 3/4 by norm_num [exponent]] at hC
  exact ⟨C,hC⟩

#print axioms interpolate_dyadic
#print axioms interpolate

end ADM.Quantum.TorusInterpolation
