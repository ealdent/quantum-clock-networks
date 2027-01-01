import RetardedProperPath
import ScalarScaleSpatial
import ResponseKinetic

/-! # Pulling the two kinetic blocks through every polynomial -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value
open Wheeler.Poly (ev gamma kin)

theorem scalar_matter (z : Q) (s : ℝ) (r : R) (p q : Fields J) :
    matterPair (rescalar s z) r p q =
      Real.exp (-2*s) • matterPair z r (scalarJac s p) (scalarJac s q) := by
  rw [matter_pair,matter_pair,show nu (rescalar s z) = nu z from fixed_nu _ _]
  have h (p : Fields J) : scalarJac s p none = Real.exp s • p none := rfl
  simp only [h,mul_smul_comm,smul_mul_assoc,smul_smul,← Real.exp_add,
    show -2*s + (s+s) = 0 by ring,Real.exp_zero,one_smul]

theorem scalar_grav (z : Q) (s : ℝ) (r : R) (p q : Fields J) :
    gravPair (rescalar s z) r p q = gravPair z r (scalarJac s p) (scalarJac s q) := by
  rw [gravPair,gravPair,scalarJac_pack,scalarJac_pack,
    show nu (rescalar s z) = nu z from fixed_nu _ _]
  rfl

/-- Transport the action of a potential-free normal to a linear combination
of the full kinetic term and the scalar term. -/
def ScaleRule (s : ℝ) (r : R) (n : region.calculus.Normal) (x y : ℝ) : Prop :=
  ∀ z a b, v₀ (rescalar s z) (n.N a b) =
    x * v₀ z (Half.halfGamma r (scalarLabel s a) (scalarLabel s b)) +
    y * v₀ z ((scalarNormal r).N (scalarLabel s a) (scalarLabel s b))

theorem rule_scalar (s : ℝ) (r : R) :
    ScaleRule s r (scalarNormal r) 0 (Real.exp (-2*s)) := by
  intro z a b
  rw [zero_mul,zero_add,scalar_gamma,scalar_gamma,scalarLabel_mom,scalarLabel_mom]
  exact (congrArg avg (scalar_matter z s r _ _)).trans (map_smul avg _ _)

theorem rule_half (s : ℝ) (r : R) :
    ScaleRule s r (region.normal (lapseKernel (Half.lapse r)) 0)
      1 (Real.exp (-2*s)-1) := by
  intro z a b
  change v₀ (rescalar s z) (Half.halfGamma r a b) = _
  rw [one_mul,mixed_value,mixed_value,scalar_gamma,scalarLabel_mom,scalarLabel_mom,
    scalar_grav,scalar_matter]
  simp only [matterPair,map_add,map_smul,smul_eq_mul]
  ring

variable {s : ℝ} {r : R} {n : region.calculus.Normal} {x y : ℝ}

theorem ScaleRule.gamma_poly (h : ScaleRule s r n x y) (z : Q) (p q : Poly L) :
    ev (v₀ (rescalar s z)) (gamma n.N p q) =
      x * ev (v₀ z) (gamma (Half.halfGamma r) (relabelScalar s p) (relabelScalar s q)) +
      y * ev (v₀ z) (gamma (scalarNormal r).N (relabelScalar s p) (relabelScalar s q)) := by
  induction p with
  | lit => simp [relabelScalar]
  | atom a =>
    induction q with
    | atom b => exact h z a b
    | lit => simp [relabelScalar]
    | add _ _ i j =>
      simp only [relabelScalar,Poly.ev_gamma_add_right] at i j ⊢
      rw [i,j]
      ring
    | mul _ _ i j =>
      simp only [relabelScalar,Poly.ev_gamma_mul_right,relabelScalar_ev] at i j ⊢
      rw [i,j]
      ring
  | add _ _ i j =>
    rw [relabelScalar,Poly.ev_gamma_add_left,Poly.ev_gamma_add_left,
      Poly.ev_gamma_add_left,i,j]
    ring
  | mul _ _ i j =>
    rw [relabelScalar,Poly.ev_gamma_mul_left,Poly.ev_gamma_mul_left,
      Poly.ev_gamma_mul_left,relabelScalar_ev,relabelScalar_ev,i,j]
    ring

theorem ScaleRule.kin_poly (h : ScaleRule s r n x y) (z : Q) (p : Poly L) :
    ev (v₀ (rescalar s z)) (kin n.N p) =
      x * ev (v₀ z) (kin (Half.halfGamma r) (relabelScalar s p)) +
      y * ev (v₀ z) (kin (scalarNormal r).N (relabelScalar s p)) := by
  induction p with
  | lit | atom => simp [relabelScalar]
  | add _ _ i j =>
    rw [relabelScalar,Poly.ev_kin_add,Poly.ev_kin_add,Poly.ev_kin_add,i,j]
    ring
  | mul _ _ i j =>
    rw [relabelScalar,Poly.ev_kin_mul,Poly.ev_kin_mul,Poly.ev_kin_mul,
      relabelScalar_ev,relabelScalar_ev,i,j,h.gamma_poly]
    ring

theorem ScaleRule.wave (h : ScaleRule s r n x y) (hu : n.U = 0) (p : Wave) :
    rho s (Calculus.H region.locality n p) =
      (x:ℂ) • Half.halfK r (rho s p) + (y:ℂ) • kinetic r (rho s p) := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [rho_eval,rho_wave]
  have h' : (region.normal (lapseKernel (Half.lapse r)) 0).N = Half.halfGamma r := rfl
  have h₀ : (region.normal (lapseKernel (Half.lapse r)) 0).U = 0 := rfl
  have h₁ : (scalarNormal r).U = 0 := rfl
  unfold Half.halfK kinetic
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Calculus.H_wave]
  simp only [Domain.wave,Domain.amp,Poly.ev_H,h',h₀,h₁,hu,HJ.value_zero,h.kin_poly,
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero]
  ring

#print axioms rule_scalar
#print axioms rule_half
#print axioms ScaleRule.wave

end ADM.Quantum.Response.Order
