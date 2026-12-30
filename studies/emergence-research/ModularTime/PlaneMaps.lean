import ModularTime.FixedFiber
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix

def carries (F : ℝ → ℝ) (A : ℝ → Pair) :=
  ∀ s t, A s * transfer (t-s) = transfer (F t-F s) * A t

variable {F : ℝ → ℝ} {A : ℝ → Pair}

theorem backwards (x : ℝ) : (transfer (-x)).det = conj (transfer x).det := by
  have p (y : ℝ) : parameter (-y) = conj (parameter y) := by
    rw [parameter,parameter,map_add,map_one,map_mul,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_neg,neg_mul,mul_neg]
  rw [area,area,map_div₀,map_pow,← p,← p,mul_neg,neg_div]

theorem roundtrip (x : ℝ) : (loop x).det = (↑(‖(transfer x).det‖^2):ℂ) := by
  rw [loop,Matrix.det_mul,backwards,mul_comm,Complex.conj_mul']
  simp

theorem turn (h : carries F A) (s t : ℝ) :
    A s * loop (t-s) = loop (F t-F s) * A s := by
  rw [loop,loop,neg_sub,neg_sub,← Matrix.mul_assoc,h,Matrix.mul_assoc,h,← Matrix.mul_assoc]

theorem chain (h : carries F A) (s t u : ℝ) :
    A s * (transfer (t-s)*transfer (u-t)*transfer (s-u)) =
    transfer (F t-F s)*transfer (F u-F t)*transfer (F s-F u)*A s := by
  simp only [← Matrix.mul_assoc]
  rw [h s t, Matrix.mul_assoc _ (A t),h t u,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (A u),h u s,← Matrix.mul_assoc]

theorem translate (h : carries F A) (v : ∀ s, (A s).det ≠ 0) :
    ∀ t, F t = F 0 + t := by
  apply bare
  · intro s t
    have k := congrArg Matrix.det (turn h s t)
    rw [Matrix.det_mul,Matrix.det_mul,roundtrip,roundtrip,mul_comm (A s).det] at k
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ (v s) k.symm)
  have k := congrArg Matrix.det (chain h 0 1 2)
  rw [Matrix.det_mul,Matrix.det_mul _ (A 0),mul_comm (A 0).det] at k
  exact mul_right_cancel₀ (v 0) k.symm

/-- No continuity or surjectivity hypothesis on the relabelling.
All invertible changes of coordinates compatible with every
two-reading comparison are a common shift and a common scalar. -/
theorem classification (h : carries F A) (v : ∀ s, (A s).det ≠ 0) :
    (∀ t, F t = F 0 + t) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ t, A t = c • (1:Pair) := by
  have f := translate h v
  have k (x : ℝ) : Commute (A 0) (loop x) := by
    simpa only [sub_zero,f x,add_sub_cancel_left] using turn h 0 x
  obtain ⟨c,d⟩ := fixed_fiber (k 1) (k (-1))
  refine ⟨f,c,?_,?_⟩
  · rintro rfl
    apply v 0
    rw [d,zero_smul]
    simp
  intro t
  have q := h 0 t
  rw [f t,add_sub_cancel_left,sub_zero,d,smul_mul_assoc,one_mul] at q
  have u : IsUnit (transfer t) := Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr (nonsingular _))
  apply u.mul_right_inj.mp
  rw [← q,mul_smul_comm,mul_one]

end ModularTime.RayModel
end
