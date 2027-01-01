import GowdyBeamBorn

/-! # Spectral subbands, with no uniform cardinality bound or fixed mode cutoff -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open scoped Classical
open Defect (low high effective J)
variable {B : Prescription} {A a b h : ℝ}

def select (B : Prescription) (S : Set ℕ) : Prescription where
  F i := if i ∈ S then B.F i else silent
  c i := if i ∈ S then B.c i else 0
  scalar := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ B.scalar
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    simp [hi,silent,Form.mean]
  pair := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ B.pair
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    simp [hi,silent_pair]

theorem select_term (S : Set ℕ) (w : Modes) (i : ℕ) :
    (select B S).term w i = if i ∈ S then B.term w i else 0 := by
  by_cases hi : i ∈ S <;> simp [select,Prescription.term,hi,silent_action]

theorem finite_sum_bound (B : Prescription) :
    ∃ D : ℝ, ∀ F : Finset ℕ, ‖∑ i ∈ F, B.term rest i‖ ≤ D := by
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (B.term_sum rest) 1 zero_lt_one
  refine ⟨(∑ i ∈ s, ‖B.term rest i‖) + 1,fun F => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i => i ∈ s)]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) (hs _ ?_).le)
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ => norm_nonneg _)
  · exact Finset.disjoint_left.mpr fun _ hi => (Finset.mem_filter.mp hi).2

theorem selected_vacuum (B : Prescription) :
    ∃ D : ℝ, ∀ S : Set ℕ, ‖(select B S).act rest‖ ≤ D := by
  obtain ⟨D,hD⟩ := finite_sum_bound B
  refine ⟨D,fun S => ?_⟩
  apply le_of_tendsto ((select B S).act_limit rest).norm
  filter_upwards with n
  simp only [select_term,← Finset.sum_filter]
  exact hD _

theorem selected_bound (hb : Controlled B) :
    ∃ D : ℝ, ∀ S n r, 1 ≤ r → ‖remainder (select B S) n r‖ ≤ D*r*Defect.K n := by
  obtain ⟨C,hC,H⟩ := hb
  obtain ⟨D,hD⟩ := selected_vacuum B
  refine ⟨D+2*spread*C, fun S n r hr => ?_⟩
  have h : ∀ i, |((select B S).F i).mean| + ‖((select B S).F i).pair‖ ≤ C * freq i := by
    intro i
    by_cases hi : i ∈ S
    · simpa only [select,hi,if_true] using H i
    simp only [select,if_neg hi,silent_pair,norm_zero,add_zero]
    have e : silent.mean = 0 := by simp [silent,Form.mean]
    rw [e,abs_zero]
    exact mul_nonneg hC (freq_pos i).le
  exact (remainder_major hC h n r hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right (hD S) _)
      (zero_le_one.trans hr)) (Defect.K_pos n).le)

theorem selected_residual (hA : 0 < A) (hb : Controlled B) (S : ℝ → Set ℕ) :
    Tendsto (fun h : ℝ => (h:ℂ) • action (select B (S h)) A h -
      (ideal (select B (S h)) A h:ℂ) • initial A h) small (𝓝 0) := by
  obtain ⟨D,hD⟩ := selected_bound hb
  exact family_residual (B:=fun h => select B (S h)) hA ⟨D,fun h => hD (S h)⟩

theorem selected_ideal (A : ℝ) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (S : Set ℕ) :
    ideal (select (accumulated zero_lt_one ha hb) S) A h =
      (if 0 ∈ S then portion (low A) a b else 0) +
      (if idx h+1 ∈ S then portion (high A (idx h)) a b else 0) := by
  have e (z : Label) : classical silent z = 0 := by simp [classical,Form.eval,silent]
  rw [ideal,signalPart,mul_add,add_div]
  congr 1
  · by_cases h0 : 0 ∈ S
    · simp only [select,if_pos h0]
      exact (low_rep A h).cost hh ha hb
    simp [select,h0,e]
  · by_cases hi : idx h + 1 ∈ S
    · simp only [select,if_pos hi]
      exact (high_rep A h).cost hh ha hb
    simp [select,hi,e]

theorem high_portion (A : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun h => portion (high A (idx h)) a b) small (𝓝 ((b-a)*J A)) := by
  have h := (ideal_limit A ha hb).sub_const (portion (low A) a b)
  rw [effective_change A ha hb,add_sub_cancel_left] at h
  exact h.congr' (h_pos.mono fun _ hh => by rw [ideal_eq A hh ha hb,add_sub_cancel_left])

#print axioms selected_residual
#print axioms selected_ideal
#print axioms high_portion

end ADM.Gowdy.Beam
