import GowdyArealEnergyBase

/-! # The two inverse coordinates of the quadratic homogeneous energy

The positive and negative open momentum half-lines both cover the open
positive energy half-line. Neither coordinate is needed at the endpoint.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sign (σ : Bool) : ℝ := if σ then 1 else -1

def side (σ : Bool) := {p : ℝ | 0 < sign σ * p}

def rad (m k : ℝ) := √(2*m*k)

def energy (m p : ℝ) := p^2 / (2*m)

def weight (m k : ℝ) := √(m / rad m k)

def backWeight (m p : ℝ) := √(|p| / m)

variable {m k p : ℝ} {σ : Bool}

theorem sign_sq (σ : Bool) : sign σ ^ 2 = 1 := by cases σ <;> norm_num [sign]

theorem abs_sign (σ : Bool) : |sign σ| = 1 := by cases σ <;> norm_num [sign]

theorem sign_not (σ : Bool) : sign (!σ) = -sign σ := by cases σ <;> simp [sign]

theorem side_ne (hp : p ∈ side σ) : p ≠ 0 := by
  intro h
  simp [side, h] at hp

theorem side_measurable (σ : Bool) : MeasurableSet (side σ) :=
  measurableSet_lt measurable_const (measurable_const.mul measurable_id)

theorem side_exclusive (hp : p ∈ side σ) : p ∉ side (!σ) := by
  change 0 < sign σ * p at hp
  change ¬0 < sign (!σ) * p
  rw [sign_not, neg_mul]
  exact not_lt.mpr (neg_nonpos.mpr hp.le)

theorem rad_pos (hm : 0 < m) (hk : 0 < k) : 0 < rad m k :=
  sqrt_pos.mpr (by positivity)

theorem sq_rad (hm : 0 < m) (hk : 0 < k) : rad m k ^ 2 = 2*m*k :=
  sq_sqrt (by positivity)

theorem rad_side (σ : Bool) (hm : 0 < m) (hk : 0 < k) :
    sign σ * rad m k ∈ side σ := by
  change 0 < sign σ * (sign σ * rad m k)
  rw [← mul_assoc, ← sq, sign_sq, one_mul]
  exact rad_pos hm hk

theorem energy_pos (hm : 0 < m) (hp : p ≠ 0) : 0 < energy m p :=
  div_pos (sq_pos_of_ne_zero hp) (by positivity)

theorem energy_rad (σ : Bool) (hm : 0 < m) (hk : 0 < k) :
    energy m (sign σ * rad m k) = k := by
  rw [energy, mul_pow, sign_sq, sq_rad hm hk, one_mul,
    mul_div_cancel_left₀ _ (by positivity : 2*m ≠ 0)]

theorem rad_energy_abs (hm : 0 < m) (p : ℝ) : rad m (energy m p) = |p| := by
  rw [rad, energy, mul_div_cancel₀ _ (by positivity : 2*m ≠ 0), sqrt_sq_eq_abs]

theorem rad_energy (hm : 0 < m) (hp : p ∈ side σ) : sign σ * rad m (energy m p) = p := by
  rw [rad_energy_abs hm]
  cases σ
  · have h : p < 0 := by simpa [side, sign] using hp
    simp [sign, abs_of_neg h]
  have h : 0 < p := by simpa [side, sign] using hp
  simp [sign, abs_of_pos h]

theorem weight_back (σ : Bool) (hm : 0 < m) (hk : 0 < k) :
    weight m k * backWeight m (sign σ * rad m k) = 1 := by
  have hr := rad_pos hm hk
  rw [weight, backWeight, abs_mul, abs_sign, one_mul, abs_of_pos hr,
    ← sqrt_mul (by positivity), div_mul_div_cancel₀ hr.ne', div_self hm.ne', sqrt_one]

theorem back_weight (hm : 0 < m) (hp : p ≠ 0) :
    backWeight m p * weight m (energy m p) = 1 := by
  rw [weight, backWeight, rad_energy_abs hm, ← sqrt_mul (by positivity),
    div_mul_div_cancel₀ hm.ne', div_self (abs_ne_zero.mpr hp), sqrt_one]

theorem momentum_deriv (σ : Bool) (hm : 0 < m) (hk : 0 < k) :
    HasDerivAt (fun x => sign σ * rad m x) (sign σ * (m / rad m k)) k := by
  have h := ((hasDerivAt_id' k).const_mul (2*m)).sqrt (by positivity)
  refine (h.const_mul (sign σ)).congr_deriv ?_
  unfold rad
  ring

theorem energy_deriv (hm : 0 < m) (p : ℝ) :
    HasDerivAt (energy m) (p/m) p := by
  refine (((hasDerivAt_id' p).pow 2).div_const (2*m)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp

def toMomentum (σ : Bool) (hm : 0 < m) : Branch where
  src := Ioi 0
  dst := side σ
  f k := sign σ * rad m k
  g := energy m
  J k := sign σ * (m / rad m k)
  ms := measurableSet_Ioi
  mf := by unfold rad; fun_prop
  mj := by unfold rad; fun_prop
  maps := fun _ hk => rad_side σ hm hk
  back := fun _ hp => energy_pos hm (side_ne hp)
  left := fun _ hk => energy_rad σ hm hk
  right := fun _ hp => rad_energy hm hp
  dif := fun _ hk => momentum_deriv σ hm hk
  inv := fun p _ => (energy_deriv hm p).differentiableAt.differentiableWithinAt

def toEnergy (σ : Bool) (hm : 0 < m) : Branch where
  src := side σ
  dst := Ioi 0
  f := energy m
  g k := sign σ * rad m k
  J p := p/m
  ms := side_measurable σ
  mf := by unfold energy; fun_prop
  mj := by fun_prop
  maps := (toMomentum σ hm).back
  back := (toMomentum σ hm).maps
  left := (toMomentum σ hm).right
  right := (toMomentum σ hm).left
  dif := fun p _ => energy_deriv hm p
  inv := fun _ hk => (momentum_deriv σ hm hk).differentiableAt.differentiableWithinAt

theorem rad_ae (σ : Bool) (hm : 0 < m) {P : ℝ → Prop} (h : ∀ᵐ p ∂volume, P p) :
    ∀ᵐ k ∂volume, 0 < k → P (sign σ * rad m k) := (toMomentum σ hm).ae h

theorem energy_ae (σ : Bool) (hm : 0 < m) {P : ℝ → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ p ∂volume, p ∈ side σ → P (energy m p) := (toEnergy σ hm).ae h

#print axioms sign
#print axioms side
#print axioms rad
#print axioms energy
#print axioms weight
#print axioms backWeight
#print axioms sign_sq
#print axioms abs_sign
#print axioms sign_not
#print axioms side_ne
#print axioms side_measurable
#print axioms side_exclusive
#print axioms rad_pos
#print axioms sq_rad
#print axioms rad_side
#print axioms energy_pos
#print axioms energy_rad
#print axioms rad_energy_abs
#print axioms rad_energy
#print axioms weight_back
#print axioms back_weight
#print axioms momentum_deriv
#print axioms energy_deriv
#print axioms toMomentum
#print axioms toEnergy
#print axioms rad_ae
#print axioms energy_ae

end ADM.Gowdy.ArealEnergy
