import Frontiers.path_capacity.extensions.DateRigidity

/-! A pair saturating the stationary envelope has gap π, with a prescribed product of its two populations. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

open PathQubit
def resonant (L : ℝ) : Prop :=
  ∃ a b : C.active, univ = {a,b} ∧ a.val-b.val = π ∧ C.mass a * C.mass b = (L/π)^2

variable {a b : C.active}

theorem two_sums (h : univ = ({a,b} : Finset C.active)) (ab : a ≠ b) :
    C.mass a + C.mass b = 1 ∧ C.spread^2 = C.mass a * C.mass b * (a.val-b.val)^2 ∧
    (∑ i, negMulLog (C.mass i)) = ent (4*(C.mass a * C.mass b)) := by
  have s := C.mass_sum
  have m : (∑ i, C.mass i * i.val) = C.mean := C.grouped (fun x => x)
  have v : (∑ i, C.mass i * (i.val-C.mean)^2) = C.variance := C.grouped (fun x => (x-C.mean)^2)
  rw [h,sum_pair ab] at s m v
  refine ⟨s,?_,?_⟩
  · rw [spread,Real.sq_sqrt C.variance_pos,← v,← m,show C.mass a = 1 - C.mass b by linarith]
    ring
  rw [h,sum_pair ab,← mul_assoc]
  exact pair_eq s

theorem pair_criterion {L : ℝ} (c : C.active.card = 2)
    (eq : (∑ i, negMulLog (C.mass i)) = ceiling L)
    (len : C.spread = L) (lo : 0 ≤ L) (hi : L ≤ π/2) : C.resonant L := by
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp
    (show (univ : Finset C.active).card = 2 by simpa using c)
  obtain ⟨s,m,v⟩ := C.two_sums h ab
  have p := C.mass_pos a
  have q := C.mass_pos b
  have i : 4*(C.mass a * C.mass b) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,by nlinarith [congrArg (fun x : ℝ => x^2) s,sq_nonneg (C.mass a-C.mass b)]⟩
  have k := ent_strict.injOn i (width_in lo hi) (v.symm.trans eq)
  unfold width at k
  have w : C.mass a * C.mass b = (L/π)^2 := by linarith
  have r : C.mass a * C.mass b * π^2 = C.spread^2 := by rw [w,len,div_pow];field_simp
  have g := mul_left_cancel₀ (mul_pos p q).ne' (m.symm.trans r.symm)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ g with l|l
  · exact ⟨a,b,h,l,w⟩
  exact ⟨b,a,h.trans (Finset.pair_comm _ _),by linarith,(mul_comm _ _).trans w⟩

theorem resonant_law (μ : Measure Interval) {L : ℝ} (h : C.quiet (C.source.average μ))
    [IsProbabilityMeasure μ] (r : C.resonant L) : μ = balanced := by
  obtain ⟨a,b,_,g,_⟩ := r
  have k := C.phase_cancel μ h a.property b.property (by linarith [pi_pos])
  rw [g] at k
  exact endpoint_law μ k

end
end PathClock.Clock
