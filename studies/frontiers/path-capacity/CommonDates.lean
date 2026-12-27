import Frontiers.path_capacity.extensions.BlockEntropy
import Frontiers.path_capacity.extensions.ConnectedSource
import Frontiers.path_capacity.extensions.TimeEntropy

/-! The exact finite reduction preserves every matrix entry in particular. Center dates, fold by reflection and use only the real part of each vanishing moment. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

open ClockStationary
variable {n : ℕ} (t : Fin n → Interval) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)

def folded : Dates (Fin n) where
  w := p
  y i := π * |(t i).val-1/2|
  pos := hp
  total := sp
  lo _ := by positivity
  hi i := by
    have b : |(t i).val-1/2| ≤ 1/2 := abs_le.mpr
      ⟨by linarith [(t i).property.1],by linarith [(t i).property.2]⟩
    linarith [mul_le_mul_of_nonneg_left b pi_pos.le]

include hp in
theorem finite_mix :
    C.source.average (tickets t p) = (C.source.sample t).mix p := by
  ext i j
  simp only [Source.average,Matrix.of_apply,integral_tickets t hp,Ensemble.mix,Matrix.sum_apply,
    smul_apply,smul_eq_mul,Source.sample,Function.comp_apply,Complex.real_smul]

theorem rotate (a b m r : ℝ) :
    cos (((a-m)/π - (b-m)/π) * (π * |r-1/2|)) =
      (wave (-(a-b)/2) * wave ((a-b)*r)).re := by
  rw [← wave_add,wave_re,show ((a-m)/π - (b-m)/π) * (π * |r-1/2|) =
    (a-b)* |r-1/2| by field_simp [pi_ne_zero];ring]
  rcases le_total 0 (r-1/2) with h|h
  · rw [abs_of_nonneg h];congr 1;ring
  rw [abs_of_nonpos h,mul_neg,cos_neg];congr 1;ring

theorem finite_zeros (h : C.quiet (C.source.average (tickets t p))) :
    zeros (folded t hp sp) C.shifted := by
  intro a b ab
  have ne : a.val ≠ b.val := fun e => ab (Subtype.ext e)
  constructor
  · intro k
    unfold shifted at k
    field_simp [pi_ne_zero] at k
    exact ne (by linarith)
  have m := C.phase_cancel _ h a.property b.property ne
  rw [integral_tickets t hp] at m
  have q := congrArg (fun z : ℂ => (wave (-(a.val-b.val)/2) * z).re) m
  simp only [Finset.mul_sum,mul_smul_comm,Complex.re_sum,Complex.smul_re,smul_eq_mul,mul_zero,Complex.zero_re] at q
  simp only [Dates.zero,folded,shifted,rotate]
  exact q

theorem common [NeZero d] (μ : Measure Interval) [IsProbabilityMeasure μ]
    (h : C.quiet (C.source.average μ)) :
    ∃ n, ∃ A : Dates (Fin (n+1)), zeros A C.shifted := by
  obtain ⟨n,_,u,q,hq,_,sq,e,_⟩ := C.source.connected μ ((C.length_iff _).mpr le_rfl)
  refine ⟨n,folded u hq sq,C.finite_zeros u hq sq ?_⟩
  rwa [C.finite_mix u hq,e]

end
end PathClock.Clock
