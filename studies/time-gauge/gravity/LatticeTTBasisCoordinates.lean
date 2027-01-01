import LatticeTTBasisBase
import LatticeTTGauge

/-! The TT subspace at nonzero p is detected by just two real entries.
A coordinate with nonzero momentum is used as a pivot. Nothing is divided
by an individual component that might vanish on another lattice ray. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {p : Lattice} {A B : Tensor ℝ}

theorem TT.add (ha : TT p A) (hb : TT p B) : TT p (A+B) := by
  refine ⟨fun i j => ?_,?_,fun j => ?_⟩
  · simp only [Pi.add_apply,ha.1 i j,hb.1 i j]
  · simp only [diag,Pi.add_apply,Finset.sum_add_distrib]
    rw [show (∑ i, A i i) = 0 from ha.2.1,show (∑ i, B i i) = 0 from hb.2.1,add_zero]
  · simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,ha.2.2,hb.2.2,add_zero]

theorem TT.sub (ha : TT p A) (hb : TT p B) : TT p (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using ha.add (hb.scale (-1))

private theorem determine (i j k : I) (hi : p i ≠ 0)
    (perm : ∀ f : I → ℝ, ∑ a, f a = f i + f j + f k)
    (ha : TT p A) (hj : A j j = 0) (hk : A j k = 0) : A = 0 := by
  have h : (p i:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  have h₀ := ha.2.2 i
  have h₁ := ha.2.2 j
  have h₂ := ha.2.2 k
  have ht := ha.2.1
  simp only [diag,perm,ha.1 j i,ha.1 k j,ha.1 k i,hj,hk,mul_zero,add_zero] at h₀ h₁ h₂ ht
  have hij : A i j = 0 := (mul_eq_zero.mp h₁).resolve_left h
  rw [hij,mul_zero,add_zero] at h₀
  have hkk : A k k = 0 := by
    apply (mul_eq_zero.mp (show ((p i:ℝ)^2 + (p k:ℝ)^2) * A k k = 0 by
      linear_combination (p i:ℝ)^2 * ht - (p i:ℝ) * h₀ + (p k:ℝ) * h₂)).resolve_left
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  rw [hkk,mul_zero,add_zero] at h₂
  rw [hkk,add_zero] at ht
  have hik := (mul_eq_zero.mp h₂).resolve_left h
  apply zero_of_norm
  simp only [pair,perm,ha.1 j i,ha.1 k j,ha.1 k i,hj,hk,hij,hkk,ht,hik,mul_zero,add_zero]

theorem two_coordinates (hp : p ≠ 0) :
    ∃ j k : I, ∀ A : Tensor ℝ, TT p A → A j j = 0 → A j k = 0 → A = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  fin_cases i
  · exact ⟨1,2,fun _ => determine 0 1 2 hi Fin.sum_univ_three⟩
  · refine ⟨2,0,fun _ => determine 1 2 0 hi ?_⟩
    intro f
    rw [Fin.sum_univ_three]
    ring
  · refine ⟨0,1,fun _ => determine 2 0 1 hi ?_⟩
    intro f
    rw [Fin.sum_univ_three]
    ring

theorem complement_zero (hp : p ≠ 0) (ha : TT p A) (hb : TT p B)
    (hu : pair A A = 2) (hv : pair B B = 2) (ho : pair A B = 0)
    {X : Tensor ℝ} (hx : TT p X) (xa : pair X A = 0) (xb : pair X B = 0) : X = 0 := by
  obtain ⟨j,k,h⟩ := two_coordinates hp
  have he (a b : ℝ) (e : a • B - b • A = 0) : a = 0 := by
    have r := congrArg (pair B) e
    rw [pair_sub,pair_mul,pair_mul,hv,pair_comm B A,ho,pair_zero] at r
    linarith
  have hd : A j j * B j k - A j k * B j j ≠ 0 := by
    intro e
    have h₁ : A j j = 0 := by
      apply he _ (B j j)
      apply h _ ((hb.scale _).sub (ha.scale _)) <;>
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      · ring
      · linear_combination e
    have h₂ : A j k = 0 := by
      apply he _ (B j k)
      apply h _ ((hb.scale _).sub (ha.scale _)) <;>
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      · linear_combination -e
      · ring
    have hz := h _ ha h₁ h₂
    rw [hz,zero_pair] at hu
    norm_num at hu
  let d := A j j * B j k - A j k * B j j
  let a := X j j * B j k - X j k * B j j
  let b := A j j * X j k - A j k * X j j
  have e : d • X - (a • A + b • B) = 0 := by
    apply h _ ((hx.scale _).sub ((ha.scale _).add (hb.scale _))) <;>
      simp only [d,a,b,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have ex := congrArg (pair X) e
  rw [pair_sub,pair_add,pair_mul,pair_mul,pair_mul,xa,xb,mul_zero,mul_zero,add_zero,
    sub_zero,pair_zero] at ex
  exact zero_of_norm ((mul_eq_zero.mp ex).resolve_left hd)

#print axioms two_coordinates
#print axioms complement_zero
end ADM.Quantum.LatticeTT
