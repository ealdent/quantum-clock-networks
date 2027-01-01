import GowdyArealReductionScale
import GowdyArealCharge

/-! # All periodic canonical pairs and the residual spatial constraint -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

/-- The canonical field and momentum at physical area R, including their means. -/
def normalize (ε L R : ℝ) (d : Data) : Data where
  g x := Q R (d.g x)
  p x := P ε L R (d.g x) (d.p x)
  g2 := contDiff_const.mul d.g2
  p1 := contDiff_const.mul (d.p1.add ((d.g2.of_le (by norm_num)).div_const _))

def original (ε L R : ℝ) (d : Data) : Data where
  g x := d.g x / √R
  p x := d.p x / (ε * L / √R) - d.g x / √R / 2
  g2 := d.g2.div_const _
  p1 := (d.p1.div_const _).sub (((d.g2.of_le (by norm_num)).div_const _).div_const _)

theorem normalized_circle (ε L R : ℝ) (h : d.Circle) : (normalize ε L R d).Circle := by
  constructor <;> intro x <;> simp only [normalize,h.1 x,h.2 x]

theorem original_circle (ε L R : ℝ) (h : d.Circle) : (original ε L R d).Circle := by
  constructor <;> intro x <;> simp only [original,h.1 x,h.2 x]

theorem invert (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (d : Data) :
    original ε L R (normalize ε L R d) = d ∧
    normalize ε L R (original ε L R d) = d := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have h₁ := (sqrt_pos.mpr hR).ne'
  have h₂ : ε * L / √R ≠ 0 := by positivity
  constructor <;> apply Data.ext <;> intro x <;>
    simp [original,normalize,Q,P,mul_div_cancel_left₀ _ h₁,mul_div_cancel_left₀ _ h₂,
      mul_div_cancel₀ _ h₁,mul_div_cancel₀ _ h₂]

theorem field_pair (hR : 0 < R) (ε L : ℝ) (d e : Data) :
    Data.omega (normalize ε L R d) (normalize ε L R e) = ε * L * Data.omega d e := by
  rw [Data.omega,Data.omega,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [normalize,Q,P]
  field_simp
  ring

theorem total_gradient (h : d.Circle) :
    (∫ x in 0..2*π, d.g x * deriv d.g x) = 0 := by
  have hc := d.g2.continuous.mul (d.g2.continuous_deriv (by norm_num))
  have hd (x : ℝ) : HasDerivAt (fun t => d.g t ^ 2/2) (d.g x * deriv d.g x) x := by
    convert (((d.g2.differentiable (by norm_num) x).hasDerivAt.pow 2).div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), show d.g (2*π) = d.g 0 by simpa using h.1 0,sub_self]

theorem momentum (hR : 0 < R) (ε L : ℝ) (h : d.Circle) :
    (normalize ε L R d).momentum = ε * L * d.momentum := by
  have hi := d.g2.continuous_deriv (by norm_num)
  have he (x : ℝ) : (normalize ε L R d).p x * deriv (normalize ε L R d).g x =
      ε * L * (d.p x * deriv d.g x + (d.g x * deriv d.g x)/2) := by
    have hd : deriv (normalize ε L R d).g x = √R * deriv d.g x :=
      (((d.g2.differentiable (by norm_num) x).hasDerivAt).const_mul (√R)).deriv
    rw [hd]
    simp only [normalize,P]
    field_simp
  unfold Data.momentum
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((d.p1.continuous.mul hi).intervalIntegrable _ _)
      (((d.g2.continuous.mul hi).div_const 2).intervalIntegrable _ _),
    intervalIntegral.integral_div,total_gradient h,zero_div,add_zero]

theorem full_data (d : Data) (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (m : ℝ) :
    let s := R/L
    let e := original ε L R d
    (∃! c : ℝ, ∃ φ γ, Development e s c φ γ ∧ logMomentum ε L s e γ = m) ↔
      d.Circle ∧ d.momentum = 0 := by
  intro s e
  rw [canonical_data e (div_pos hR hL) hε hL m]
  have he : normalize ε L R e = d := (invert hε hL hR d).2
  constructor
  · rintro ⟨hp,hz⟩
    rw [← he]
    exact ⟨normalized_circle _ _ _ hp,by rw [momentum hR _ _ hp,hz,mul_zero]⟩
  rintro ⟨hp,hz⟩
  have hc : e.Circle := original_circle _ _ _ hp
  have hn : ε ≠ 0 := fun e' => by simp [e'] at hε
  refine ⟨hc,mul_left_cancel₀ (mul_ne_zero hn hL.ne') ?_⟩
  rw [←momentum hR ε L hc,he,hz,mul_zero]

#print axioms normalized_circle
#print axioms original_circle
#print axioms invert
#print axioms field_pair
#print axioms total_gradient
#print axioms momentum
#print axioms full_data

end ADM.Gowdy.ArealReduction
