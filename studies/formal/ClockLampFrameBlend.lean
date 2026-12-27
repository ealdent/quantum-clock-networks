import Formal.ClockLampFrameSigns

/-!
Average the positive and negative phase patterns. The second
moment becomes the identity, while keeping the sign in the
output label preserves the large absolute contrast.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

namespace Pattern
variable (p : Pattern A I) (q : Pattern B I)

def blend : Pattern (A ⊕ B) I where
  prob := Sum.elim (fun i => p.prob i/2) (fun i => q.prob i/2)
  positive := by
    rintro (i|i)
    · exact half_pos (p.positive i)
    exact half_pos (q.positive i)
  total := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← sum_div,p.total,q.total]
    norm_num
  z := Sum.elim p.z q.z
  unit := by
    rintro (i|i)
    · exact p.unit i
    exact q.unit i

omit [Fintype I] in
theorem averaged (i j : I) :
    (p.blend q).corr i j = p.corr i j / 2 + q.corr i j / 2 := by
  simp only [blend,corr,Draw.avg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_eq_mul_div,← sum_div]

omit [Fintype I] in
theorem orthogonal (u v : I → ℂ) {t : ℝ} (f : Fits u v p t) (g : Fits u v q (-t)) :
    (p.blend q).Complete := by
  intro i j h
  rw [averaged,f i j h,g i j h,Complex.ofReal_neg]
  ring

theorem combined (u v : I → ℂ) :
    (p.blend q).gain u v = (p.gain u v + q.gain u v)/2 := by
  simp only [blend,gain,Draw.real,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    div_mul_eq_mul_div,← sum_div]

end Pattern

end ClockNetwork.LampFrame
