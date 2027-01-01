import GowdyVolumeSitesBase
import GowdyVolumeInfluenceBase

/-! # Norms and commutators in a normed ring

A common coefficient controls both the norm and the sensitivity to a
second operator. This permits composition with no division by the
sensitivity scale, including when the scale is zero.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeInfluence (comm Rate)

variable {R : Type} [NormedRing R] {Y x y : R} {d K L : ℝ}

structure Control (Y : R) (d : ℝ) (x : R) (K : ℝ) : Prop where
  norm : ‖x‖ ≤ K
  error : ‖comm x Y‖ ≤ K*d

theorem Control.nonneg (hx : Control Y d x K) : 0 ≤ K := (norm_nonneg _).trans hx.norm

theorem Control.atom (hK : 1 ≤ K) (hn : ‖x‖ ≤ K) (hd : 0 ≤ d)
    (he : ‖comm x Y‖ ≤ d) : Control Y d x K :=
  ⟨hn,he.trans (le_mul_of_one_le_left hd hK)⟩

theorem Control.add (hx : Control Y d x K) (hy : Control Y d y L) :
    Control Y d (x+y) (K+L) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hx.norm hy.norm),?_⟩
  have he : comm (x+y) Y = comm x Y + comm y Y := by
    simp only [VolumeInfluence.comm,add_mul,mul_add]
    abel
  rw [he,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hx.error hy.error)

theorem Control.sub (hx : Control Y d x K) (hy : Control Y d y L) :
    Control Y d (x-y) (K+L) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add hx.norm hy.norm),?_⟩
  have he : comm (x-y) Y = comm x Y - comm y Y := by
    simp only [VolumeInfluence.comm,sub_mul,mul_sub]
    abel
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx.error hy.error)

private theorem product_norm (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ L) : ‖x*y‖ ≤ K*L :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem Control.mul (hx : Control Y d x K) (hy : Control Y d y L) :
    Control Y d (x*y) (2*K*L) := by
  have he : comm (x*y) Y = x * comm y Y + comm x Y * y := by
    simp only [VolumeInfluence.comm,sub_mul,mul_sub,mul_assoc]
    abel
  constructor
  · rw [two_mul,add_mul]
    exact (product_norm hx.norm hy.norm).trans (le_add_of_nonneg_right
      (mul_nonneg hx.nonneg hy.nonneg))
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (product_norm hx.norm hy.error)
    (product_norm hx.error hy.norm)).trans_eq ?_)
  ring

theorem Control.bracket (hx : Control Y d x K) (hy : Control Y d y L) :
    Control Y d (comm x y) (4*K*L) := by
  rw [show 4*K*L = 2*K*L + 2*L*K by ring]
  exact (hx.mul hy).sub (hy.mul hx)

theorem Control.zero (hx : Control Y 0 x K) : comm Y x = 0 := by
  have he := hx.error
  rw [mul_zero] at he
  have h := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

theorem Control.smul [NormedSpace ℝ R] [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (hx : Control Y d x K) {a : ℝ} (ha : |a| ≤ L) : Control Y d (a • x) (L*K) := by
  have hl := (abs_nonneg _).trans ha
  constructor
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha hx.norm (norm_nonneg _) hl
  have he : comm (a • x) Y = a • comm x Y := by
    rw [VolumeInfluence.comm,smul_mul_assoc,mul_smul_comm,VolumeInfluence.comm,smul_sub]
  rw [he,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul ha hx.error (norm_nonneg _) hl

theorem Control.pair {ι : Type} [DecidableEq ι] (f : ι → R)
    (h : ∀ i, Control Y d (f i) K) (a b : ι) :
    Control Y d (∑ i ∈ ({a,b} : Finset ι), f i) (K+K) := by
  by_cases hab : a=b
  · subst b
    rw [Finset.pair_eq_singleton,Finset.sum_singleton]
    constructor
    · exact (h a).norm.trans (le_add_of_nonneg_right (h a).nonneg)
    rw [add_mul]
    exact (h a).error.trans (le_add_of_nonneg_right ((norm_nonneg _).trans (h a).error))
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hab),Finset.sum_singleton]
  exact (h a).add (h b)


#print axioms Control
#print axioms Control.nonneg
#print axioms Control.atom
#print axioms Control.add
#print axioms Control.sub
#print axioms Control.mul
#print axioms Control.bracket
#print axioms Control.zero
#print axioms Control.smul
#print axioms Control.pair
end ADM.Gowdy.VolumeSites
