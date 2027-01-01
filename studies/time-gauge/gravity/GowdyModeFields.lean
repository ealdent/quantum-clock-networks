import GowdyModeRegular

/-! # Real standing waves and the remaining Gowdy metric coefficient

The homogeneous momentum b, spatial phase θ and both additive
constants are arbitrary. The time primitive is elementary in the
canonical pair, since (p² + k²t²q²)' = 2k²tq². -/
noncomputable section
namespace ADM.Gowdy.Mode
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 950000

variable {k t : ℝ} (m : Mode k)

def phi (a b θ : ℝ) : Field := fun z =>
  a + b * Real.log z.1 + m.q z.1 * Real.cos (k*z.2 + θ)

def drift (b d t : ℝ) : ℝ :=
  d + (b^2/2) * Real.log t + (m.p t ^ 2 + k^2 * t^2 * m.q t ^ 2) / 4

def gamma (b d θ : ℝ) : Field := fun z =>
  m.drift b d z.1 + b * m.q z.1 * Real.cos (k*z.2 + θ) +
    m.p z.1 * m.q z.1 / 2 * Real.cos (k*z.2 + θ)^2

theorem phi_smooth (a b θ : ℝ) (z : ℝ × ℝ) (ht : 0 < z.1) :
    ContDiffAt ℝ ∞ (m.phi a b θ) z := by
  have hq : ContDiffAt ℝ ∞ m.q z.1 := m.smooth.1.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hl : ContDiffAt ℝ ∞ Real.log z.1 := Real.contDiffAt_log.mpr ht.ne'
  unfold phi
  fun_prop

theorem gamma_smooth (b d θ : ℝ) (z : ℝ × ℝ) (ht : 0 < z.1) :
    ContDiffAt ℝ ∞ (m.gamma b d θ) z := by
  have hq : ContDiffAt ℝ ∞ m.q z.1 := m.smooth.1.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hp : ContDiffAt ℝ ∞ m.p z.1 := m.smooth.2.contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hl : ContDiffAt ℝ ∞ Real.log z.1 := Real.contDiffAt_log.mpr ht.ne'
  unfold gamma drift
  fun_prop

theorem phi_regular (a b θ : ℝ) : Regular (m.phi a b θ) :=
  regular_of_c2 fun z ht => (m.phi_smooth a b θ z ht).of_le (WithTop.coe_le_coe.mpr le_top)

theorem gamma_regular (b d θ : ℝ) : Regular (m.gamma b d θ) :=
  regular_of_c2 fun z ht => (m.gamma_smooth b d θ z ht).of_le (WithTop.coe_le_coe.mpr le_top)

theorem drift_deriv (b d : ℝ) (ht : 0 < t) :
    HasDerivAt (m.drift b d) (b^2/(2*t) + k^2 * t * m.q t ^ 2 / 2) t := by
  have hd := (((Real.hasDerivAt_log ht.ne').const_mul (b^2/2)).const_add d).add
    (((m.dp ht |>.pow 2).add
      ((((hasDerivAt_id' t).pow 2).const_mul (k^2)).mul ((m.dq ht).pow 2))).div_const 4)
  convert hd using 1
  norm_num
  field_simp
  ring

theorem phi_periodic {n : ℕ} (f : Mode (n:ℝ)) (a b θ t : ℝ) :
    Function.Periodic (fun x => f.phi a b θ (t,x)) (2 * Real.pi) := by
  intro x
  have h : (n:ℝ)*(x+2*Real.pi)+θ = (n:ℝ)*x+θ + n*(2*Real.pi) := by ring
  simp only [phi, h, Real.cos_add_nat_mul_two_pi]

theorem gamma_periodic {n : ℕ} (f : Mode (n:ℝ)) (b d θ t : ℝ) :
    Function.Periodic (fun x => f.gamma b d θ (t,x)) (2 * Real.pi) := by
  intro x
  have h : (n:ℝ)*(x+2*Real.pi)+θ = (n:ℝ)*x+θ + n*(2*Real.pi) := by ring
  simp only [gamma, h, Real.cos_add_nat_mul_two_pi]

#print axioms phi_smooth
#print axioms gamma_smooth
#print axioms phi_regular
#print axioms gamma_regular
#print axioms drift_deriv
#print axioms phi_periodic
#print axioms gamma_periodic
end ADM.Gowdy.Mode
