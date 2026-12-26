import Formal.ClockWitnessPointer

/-!
For every strictly positive vector of weights an explicit
normalized record attains the corresponding upper bound.
No limiting measurement argument is required.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

variable (b : ZMod d → ℝ)
def lengthSq := ∑ q, (b q)⁻¹ ^ 2
def levelAt (q : ZMod d) := (b q)⁻¹ / Real.sqrt (lengthSq b)
def memory := written (levelAt b)
variable (p : ∀ q, 0 < b q)
include p

theorem length_pos : 0 < lengthSq b :=
  sum_pos (fun q _ => pow_pos (inv_pos.mpr (p q)) 2) univ_nonempty

theorem memory_mass : mass (memory b) = 1 := by
  rw [memory,written_total]
  simp only [levelAt,div_pow,Real.sq_sqrt (length_pos b p).le,← sum_div]
  exact div_self (length_pos b p).ne'

theorem memory_score :
    score (pointer d).detector (memory b) = inverseMean b * weightedMass b (change (memory b)) := by
  have e (q) : b q * weight (change (memory b) q) = (b q)⁻¹ / lengthSq b := by
    rw [memory,written_mass,levelAt,div_pow,Real.sq_sqrt (length_pos b p).le]
    have h := (p q).ne'
    field_simp
  rw [weightedMass]
  simp only [e,← sum_div]
  rw [memory,written_score]
  simp only [levelAt,← sum_div,div_pow,Real.sq_sqrt (length_pos b p).le,inverseMean]
  ring

theorem saturates :
    IsGreatest {r | ∃ Q : Meter d (ZMod d), score Q (memory b) = r}
      (inverseMean b * weightedMass b (change (memory b))) := by
  refine ⟨⟨(pointer d).detector,memory_score b p⟩,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact score_bound Q _ _ p

omit p in
theorem perfect : score (pointer d).detector (memory (fun _ : ZMod d => 1)) = 1 := by
  let v : ZMod d → ℝ := fun _ => 1
  have h : ∀ q, 0 < v q := fun _ => one_pos
  rw [memory_score v h]
  have k : weightedMass v (change (memory v)) = 1 := by
    simpa only [weightedMass,mass,v,one_mul] using
      (fourier_mass (memory v)).trans (memory_mass v h)
  rw [k,mul_one]
  simp only [inverseMean,v,inv_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast NeZero.ne d)

end ClockNetwork.Witness
