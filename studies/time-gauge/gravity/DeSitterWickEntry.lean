import DeSitterWickMomentum

/-! # Matrix elements on the actual paired occupation basis -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

def oriented (q : Bool) (z : ℂ) : ℂ := if q then z else -z

theorem oriented_flip (q : Bool) (z : ℂ) : oriented (!q) (-conj z) = conj (oriented q z) := by
  cases q <;> simp [oriented]

theorem oriented_norm (q : Bool) (z : ℂ) : ‖oriented q z‖ = ‖z‖ := by
  cases q <;> simp [oriented]

variable (e : Catalog) (g : Triad) (q : Bool) (j : Signs) (w z : Pattern)

def rung : Space := (ladder e g q j w:ℂ) • vector (target e g q j w)

def entry (b : ℂ) : Space := oriented q b • rung e g q j w

def monomial (b : Signs → ℂ) : Space :=
  ∑ j : Signs, ∑ q : Bool, entry e g q j w (b j)

theorem entry_fixed (hw : momentum e w = 0) (b : ℂ) : entry e g q j w b ∈ fixed e := by
  rw [entry,rung]
  by_cases h : ladder e g q j w = 0
  · simp [h]
  refine (fixed e).smul_mem _ ((fixed e).smul_mem _ ((vector_iff e _).mpr ?_))
  rw [momentum_target e g q j w h,hw]

theorem monomial_fixed (hw : momentum e w = 0) (b : Signs → ℂ) :
    monomial e g w b ∈ fixed e :=
  (fixed e).sum_mem fun _ _ => (fixed e).sum_mem fun _ _ => entry_fixed e g _ _ w hw _

theorem forward (h : ladder e g q j w ≠ 0) (ht : target e g q j w = z) :
    ladder e g (!q) (flip j) z = ladder e g q j w ∧
    target e g (!q) (flip j) z = w := by
  subst z
  exact (target_back e g q j w h).symm

theorem rung_adjoint :
    ⟪rung e g q j w,vector z⟫_ℂ =
      ⟪vector w,rung e g (!q) (flip j) z⟫_ℂ := by
  classical
  rw [rung,rung,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    orthonormal_iff_ite.mp Occupation.orthonormal,orthonormal_iff_ite.mp Occupation.orthonormal]
  by_cases h : ladder e g q j w ≠ 0 ∧ target e g q j w = z
  · obtain ⟨hr,ht⟩ := forward e g q j w z h.1 h.2
    rw [if_pos h.2,if_pos ht.symm,hr]
  have h' : ¬(ladder e g (!q) (flip j) z ≠ 0 ∧ w = target e g (!q) (flip j) z) := by
    rintro ⟨hr,ht⟩
    have u := forward e g (!q) (flip j) z w hr ht.symm
    rw [Bool.not_not,flip_flip] at u
    exact h ⟨u.1.symm ▸ hr,u.2⟩
  push Not at h h'
  by_cases l : ladder e g q j w = 0
  · rw [l,Complex.ofReal_zero,zero_mul]
    by_cases r : ladder e g (!q) (flip j) z = 0
    · rw [r,Complex.ofReal_zero,zero_mul]
    rw [if_neg (h' r),mul_zero]
  rw [if_neg (h l),mul_zero]
  by_cases r : ladder e g (!q) (flip j) z = 0
  · rw [r,Complex.ofReal_zero,zero_mul]
  rw [if_neg (h' r),mul_zero]

theorem entry_adjoint (b : ℂ) :
    ⟪entry e g q j w b,vector z⟫_ℂ =
      ⟪vector w,entry e g (!q) (flip j) z (-conj b)⟫_ℂ := by
  rw [entry,entry,inner_smul_left,inner_smul_right,oriented_flip,rung_adjoint]

def switches : Signs ≃ Signs := ⟨flip,flip,flip_flip,flip_flip⟩

theorem monomial_symmetric (b : Signs → ℂ) (hb : ∀ j, b (flip j) = -conj (b j)) :
    ⟪monomial e g w b,vector z⟫_ℂ = ⟪vector w,monomial e g z b⟫_ℂ := by
  simp only [monomial,sum_inner,inner_sum]
  refine Fintype.sum_equiv switches _ _ fun j => ?_
  change _ = ∑ q, ⟪vector w,entry e g q (flip j) z (b (flip j))⟫_ℂ
  simp only [Fintype.sum_bool,entry_adjoint,hb j,Bool.not_true,Bool.not_false]
  rw [add_comm]

theorem monomial_ground (b : Signs → ℂ) :
    monomial e g 0 b = b allUp • (vector (g.pattern e) - vector (g.reverse e)) := by
  rw [monomial,Finset.sum_eq_single allUp]
  · simp only [Fintype.sum_bool,entry,rung,ladder_vacuum,Complex.ofReal_one,one_smul,
      target_vacuum,target_vacuum_neg]
    simp [oriented,sub_eq_add_neg]
  · intro j _ hj
    simp only [entry,rung,ladder_zero e g _ j hj,Complex.ofReal_zero,zero_smul,
      smul_zero,Finset.sum_const_zero]
  · simp

#print axioms entry_fixed
#print axioms rung_adjoint
#print axioms monomial_symmetric
#print axioms monomial_ground
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
