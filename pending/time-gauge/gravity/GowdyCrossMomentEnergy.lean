import GowdyCrossMomentChart

/-! # The positive log-area Hamiltonian in dilation coordinates

T is the positive time in the fields and L is fixed. The physical area
is L T. The two orientations share the positive expression below.
The signed log-area generator in these coordinates is ε times it. -/

noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Real Cauchy
open OrbitFourier (mean)
open ArealMean (center center_deriv center_means totalP totalP_eq)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {ε L R T : ℝ} {d j : Data} {φ ψ γ : Field}

/-- All terms other than the first field's kinetic energy. -/
def potential (L T : ℝ) (d j : Data) (x : ℝ) :=
  L * T^2 * (deriv d.g x)^2 / 2 +
  T^2 * exp (-(2*d.g x)) * (j.p x)^2 / (2*L) +
  L * exp (2*d.g x) * (deriv j.g x)^2 / 2

/-- Positive physical log-area energy in the original field coordinates. -/
def logHamiltonian (L T : ℝ) (d j : Data) :=
  ∫ x in 0..2*π, (d.p x)^2 / (2*L) + potential L T d j x

/-- Dependence on the momentum conjugate to the mean, and the two field pairs.
The expression has no dependence on the conjugate position. -/
def reduced (L T k : ℝ) (a b : Data) :=
  (k + D b)^2 / (4*π*L) + logHamiltonian L T a b

theorem potential_cont (L T : ℝ) (d j : Data) : Continuous (potential L T d j) := by
  have h := d.g2.continuous
  have hd := d.g2.continuous_deriv (by norm_num)
  have hj := j.g2.continuous_deriv (by norm_num)
  have hm := j.p1.continuous
  unfold potential
  fun_prop

private theorem exp_weight (q r v : ℝ) :
    exp (2*(q-r)) * (exp r*v)^2 = exp (2*q) * v^2 := by
  rw [mul_pow,sq (exp r),← exp_add,← mul_assoc,← exp_add,show 2*(q-r)+(r+r) = 2*q by ring]

theorem potential_split (L T : ℝ) (d j : Data) (x : ℝ) :
    potential L T d j x = potential L T (center d) (shape d j) x := by
  rw [potential,potential,center_deriv,shape,rescale_deriv]
  have h : (center d).g x = d.g x - m d := rfl
  have hp : (rescale (m d) j).p x = exp (-(m d)) * j.p x := rfl
  rw [h,hp,mul_assoc (T^2),mul_assoc (T^2),mul_assoc L (exp _),mul_assoc L (exp _),
    show -(2*(d.g x-m d)) = 2*(-d.g x- -m d) by ring,exp_weight,exp_weight,
    show 2*(-d.g x) = -(2*d.g x) by ring]

private theorem kinetic (L T : ℝ) (d j : Data) :
    logHamiltonian L T d j =
      (∫ x in 0..2*π, (d.p x)^2) / (2*L) + ∫ x in 0..2*π, potential L T d j x := by
  rw [logHamiltonian,intervalIntegral.integral_add
    (((d.p1.continuous.pow 2).div_const (2*L)).intervalIntegrable _ _)
    ((potential_cont L T d j).intervalIntegrable _ _),intervalIntegral.integral_div]

theorem hamiltonian_split (hL : 0 < L) (T : ℝ) (d j : Data) :
    logHamiltonian L T d j = (P d j + D (shape d j))^2 / (4*π*L) +
      logHamiltonian L T (center d) (shape d j) := by
  have he : totalP d * mean d.p / (2*L) = (totalP d)^2/(4*π*L) := by
    rw [totalP_eq]
    field_simp
    ring
  rw [kinetic,kinetic,P_add_D,ArealMass.square_split,add_div,he,
    funext (potential_split L T d j)]
  ring

theorem hamiltonian_rebuild (hL : 0 < L) (T q k : ℝ) (a b : Data)
    (ha : mean a.g = 0 ∧ mean a.p = 0) :
    logHamiltonian L T (rebuild q k a b) (rescale (-q) b) = reduced L T k a b := by
  obtain ⟨_,hk,hc,hs⟩ := split_rebuild q k a b ha
  rw [hamiltonian_split hL,hk,hc,hs,reduced]

theorem reduced_rate (L T k : ℝ) (a b : Data) :
    HasDerivAt (fun z => reduced L T z a b) ((k+D b)/(2*π*L)) k := by
  refine (((((hasDerivAt_id' k).add_const (D b)).pow 2).div_const
    (4*π*L)).add_const (logHamiltonian L T a b)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

#print axioms potential
#print axioms logHamiltonian
#print axioms reduced
#print axioms potential_cont
#print axioms potential_split
#print axioms hamiltonian_split
#print axioms hamiltonian_rebuild
#print axioms reduced_rate

end ADM.Gowdy.Cross.Moment
