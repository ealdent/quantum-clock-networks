import ClockFlow.LogPath

/-! Control regularized unitary powers and the auxiliary attenuation
simultaneously from one original commutator. -/
noncomputable section
namespace ClockFlow.Cutoff
open Set
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {Z X Y A B F G D : R} {t r s : ℝ}

namespace Curve
variable (p : Curve Z F s)

def conjugate (X : R) (t : ℝ) := p.f t*X*p.g t
def velocity (X : R) (t : ℝ) := p.c • (p.f t*(p.d t*(Z*X-X*Z)*p.d t)*p.g t)

theorem derivative (X : R) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (p.conjugate X) (p.velocity X t) t := by
  apply (((p.df t ht).mul_const X).mul (p.dg t ht)).congr_deriv
  rw [velocity,← (p.kernel t ht).move X]
  simp only [neg_smul,smul_mul_assoc,mul_smul_comm,mul_neg,mul_assoc,sub_mul,mul_sub,smul_sub]
  abel

theorem speed (X : R) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖p.velocity X t‖ ≤ s*gap Z X := by
  unfold velocity
  rw [norm_smul,p.size]
  apply mul_le_mul_of_nonneg_left _ (p.size ▸ norm_nonneg p.c)
  obtain ⟨a,b⟩ := p.small _ ht
  exact (sandwiched a b _).trans (sandwiched (p.kernel t ht).norm (p.kernel t ht).norm _)

include p

theorem control (X : R) : gap F X ≤ s*gap Z X := by
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (p.derivative X ht).hasDerivWithinAt) (fun t ht => p.speed X ht)
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero,norm_one,mul_one,conjugate,conjugate,p.start] at k
  have d := (p.small 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [gap,← p.finish,show p.f 1*X-X*p.f 1 =
    (p.f 1*X*p.g 1-X)*p.f 1 by rw [sub_mul,mul_assoc _ (p.g 1),p.inverse,mul_one]]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) d).trans k)

end Curve

theorem scaled (X A : R) (r : ℝ) : gap (r • A) X = |r| * gap A X := by
  rw [gap,gap,smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,Real.norm_eq_abs]

def Tracked (A F : R) (s : ℝ) := ∀ X, gap F X ≤ s*gap A X

theorem logs (p : Curve (r • A) F s) : Tracked A F (s*|r|) := by
  intro X
  rw [mul_assoc,← scaled]
  exact p.control _

theorem damp (d : Inverse (r • A) 1 D) : Tracked A D |r| := by
  intro X
  rw [← scaled]
  exact d.bound _

omit [NormedAlgebra ℂ R] in
theorem pair (p : Tracked A F s) (q : Tracked B G t) (hs : 0 ≤ s) :
    gap F G ≤ s*t*gap A B := by
  apply (p G).trans
  rw [mul_assoc,symmetry A G,symmetry A B]
  exact mul_le_mul_of_nonneg_left (q A) hs

end ClockFlow.Cutoff
