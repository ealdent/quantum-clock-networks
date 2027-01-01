import GowdyVolumeTwoMinPhysical

/-! # Strict concavity of the finite moving-coordinate ground energy

At any pair of distinct log areas the sum of the two subtracted forms
has a positive lower bound on the unit sphere. The same constant works
for all admissible cuts at fixed parameters and times.
-/
noncomputable section
namespace ADM.Gowdy.VolumeTwoMin
open VolumeRotor VolumeMoving
open VolumeGraph (Lattice fixed square square_inner spacing spacing_pos)
open VolumeSubtract (Cut ground ground_lower)
open VolumeMin (modulus modulus_norm)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open VolumeAccel (mean mean_add mean_scale)

section Split
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : VolumeProp.Model E} {F G : E →L[ℂ] E}

theorem affine (h : VolumeConvex.Split B F G) {a b t u v : ℝ}
    (huv : u + v = 1)
    (ht : Real.exp (2*t) = u * Real.exp (2*a) + v * Real.exp (2*b)) (x : E) :
    mean (B.C t) x = u * mean (B.C a) x + v * mean (B.C b) x := by
  have he (s : ℝ) : mean (B.C s) x = mean F x + Real.exp (2*s) * mean G x := by
    rw [h.C,mean_add,mean_scale,two_mul,Real.exp_add,sq]
  rw [he,he,he,ht]
  linear_combination -mean F x * huv

variable [Nontrivial E] [FiniteDimensional ℂ E]

theorem strict_average (h : VolumeConvex.Split B F G) {a b t u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1)
    (ht : Real.exp (2*t) = u * Real.exp (2*a) + v * Real.exp (2*b))
    (hmin : ∀ x : E, mean (B.C a) x ≤ ground B a * ‖x‖^2 →
      mean (B.C b) x ≤ ground B b * ‖x‖^2 → x = 0) :
    u * ground B a + v * ground B b < ground B t := by
  obtain ⟨x,hx,he⟩ := VolumeSubtract.ground_vector B t
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hg (r : ℝ) : ground B r ≤ mean (B.C r) x := by
    simpa only [hx,one_pow,mul_one] using ground_lower B r x
  have hm : mean (B.C t) x = ground B t := by
    simpa only [hx,one_pow,mul_one] using VolumeMin.eigen_form B t he
  rw [← hm,affine h huv ht]
  rcases (hg a).lt_or_eq with ha | ha
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha hu)
      (mul_le_mul_of_nonneg_left (hg b) hv.le)
  have hb : ground B b < mean (B.C b) x := lt_of_not_ge fun hb =>
    hx' (hmin x (by rw [hx,one_pow,mul_one,ha]) (by rw [hx,one_pow,mul_one]; exact hb))
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le hu.le)
    (mul_lt_mul_of_pos_left hb hv)

end Split

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "w" => uniform (Config N m)

theorem strict_concave (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0) :
    StrictConcaveOn ℝ (Set.Ioi (0:ℝ))
      (fun r => ground (physical A) (Real.log r / 2)) := by
  letI := VolumeSubtract.physical_nontrivial (N:=N) (m:=m) δ η hbar
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy u v hu hv huv
  have he {z : ℝ} (hz : 0 < z) : Real.exp (2 * (Real.log z / 2)) = z := by
    rw [show 2 * (Real.log z / 2) = Real.log z by ring,Real.exp_log hz]
  have hz : 0 < u • x + v • y := (convex_Ioi (0:ℝ)) hx hy hu.le hv.le huv
  have hab : Real.log x / 2 ≠ Real.log y / 2 := by
    intro ht
    exact hxy ((he hx).symm.trans (by rw [ht,he hy]))
  exact strict_average (physicalSplit A) hu hv huv
    (by rw [he hz,he hx,he hy]; rfl)
    (fun _ => physical_min (δ:=δ) hN hm hη hh hab)

theorem pair_lower (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d e : Cut (physical A)) (x : fixed A),
      c * ‖x‖^2 ≤ (⟪x,d.model.C a x⟫_ℂ).re + (⟪x,e.model.C b x⟫_ℂ).re := by
  letI := VolumeSubtract.physical_nontrivial (N:=N) (m:=m) δ η hbar
  let t := Real.log (1/2 * Real.exp (2*a) + 1/2 * Real.exp (2*b)) / 2
  have ht : Real.exp (2*t) = 1/2 * Real.exp (2*a) + 1/2 * Real.exp (2*b) := by
    unfold t
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log (by positivity)]
  have huv : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hp := strict_average (physicalSplit A) (by norm_num) (by norm_num) huv ht
    (fun _ => physical_min (δ:=δ) hN hm hη hh hab)
  refine ⟨2 * ground (physical A) t - ground (physical A) a - ground (physical A) b,
    by linarith only [hp],?_⟩
  intro d e x
  have ha : d.amount a ≤ ground (physical A) a := VolumeSubtract.maximal _ _ _
  have hb : e.amount b ≤ ground (physical A) b := VolumeSubtract.maximal _ _ _
  have hg := (ground_lower (physical A) t x).trans_eq (affine (physicalSplit A) huv ht x)
  rw [d.form,e.form]
  unfold mean at hg
  linarith only [hg,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖x‖)]

#print axioms affine
#print axioms strict_average
#print axioms strict_concave
#print axioms pair_lower
end ADM.Gowdy.VolumeTwoMin
