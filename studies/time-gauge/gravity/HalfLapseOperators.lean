import HalfLapseBase

/-!
# Local kinetic operators and the integrated test algebra

The kinetic kernel has the same ordering as the prescribed-lapse
Hamiltonian. Freezing the lapse at one configuration is legitimate
for one action. In products the local factor is varied as well.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 900000
variable (u : Interaction) (Λ : ℝ) (N M : R) (a b c : L) (z : Q) (ψ : Wave)

def localK (a : L) : Module.End ℂ Wave :=
  Calculus.H region.locality (region.normal (lapseKernel a) 0)

theorem localH_base : localH u Λ a = localK a + mult (a * energyDensity u Λ) := by
  apply LinearMap.ext
  intro p
  obtain ⟨F,G,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext q
  rw [localH,localK,LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,
    Calculus.H_wave,Calculus.H_wave,mult_apply]
  have same : (region.normal (lapseKernel a) 0).N = (localNormal u Λ a).N := rfl
  simp only [Domain.wave,Domain.amp,Poly.ev_H,same,
    show (localNormal u Λ a).U = a * energyDensity u Λ from rfl,
    show (region.normal (lapseKernel a) 0).U = 0 from rfl,
    HJ.value_zero,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_zero]
  ring

theorem localK_at :
    (localK a ψ).val z = (gravK (region.read z a) ψ).val z := by
  have e := localH_at (Interaction.const 0) 0 a z ψ
  rw [localH_base,H_base,LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,
    LinearMap.add_apply,Submodule.coe_add,Pi.add_apply,mult_apply,mult_apply,
    ← local_value] at e
  exact add_right_cancel e

theorem halfH_base : halfH u Λ N = halfK N + mult (halfU u Λ N) :=
  localH_base u Λ (lapse N)

theorem halfK_at : (halfK N ψ).val z = (gravK (N * region.read z factor) ψ).val z := by
  rw [← read_lapse]
  exact localK_at (lapse N) z ψ

theorem halfK_seed : halfK N seed = 0 := by
  apply Subtype.ext
  funext q
  rw [halfK_at,gravK_seed]

theorem halfK_atom : halfK N (atom a) = 0 := by
  apply Subtype.ext
  funext q
  rw [halfK_at,gravK_atom]

theorem halfH_seed : halfH u Λ N seed = atom (halfU u Λ N) := by
  rw [halfH_base,LinearMap.add_apply,halfK_seed,zero_add,mult_seed]

theorem halfH_atom :
    halfH u Λ N (atom a) = mult (halfU u Λ N) (atom a) := by
  rw [halfH_base,LinearMap.add_apply,halfK_atom,zero_add]

theorem halfGamma_eq :
    halfGamma N a b = lapse N * (normal (Interaction.const 0) 0 1).N a b := by
  simp only [halfGamma,localNormal,normal,Region.normal_N,Region.localPair,lapseKernel,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem halfGamma_at :
    region.calculus.value z (halfGamma N a b) =
      region.calculus.value z ((normal (Interaction.const 0) 0 (N * region.read z factor)).N a b) := by
  rw [← read_lapse,halfGamma,((localNormal _ _ _).sym z).on_atom,
    ((normal _ _ _).sym z).on_atom]
  rfl

theorem halfK_product :
    halfK N (mult a (atom b)) = (-2:ℂ) • atom (halfGamma N a b) := by
  apply Subtype.ext
  funext q
  rw [halfK_at]
  have e := gravK_mul_atom (N * region.read q factor) a b
  rw [br_apply,gravK_atom,map_zero,sub_zero] at e
  rw [e,Submodule.coe_smul_of_tower,Pi.smul_apply,atom_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,atom_apply,halfGamma_at]

theorem halfK_double :
    br (br (halfK N) (mult a)) (mult b) = (-2:ℂ) • mult (halfGamma N a b) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext q
  have e := congrArg (fun T : Module.End ℂ Wave => (T p).val q)
    (gravK_double (N * region.read q factor) a b)
  simp only [br_apply,Submodule.coe_sub,Pi.sub_apply,mult_apply,LinearMap.smul_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,halfK_at,halfGamma_at] at e ⊢
  exact e

#print axioms localH_base
#print axioms localK_at
#print axioms halfH_base
#print axioms halfH_seed
#print axioms halfK_at
#print axioms halfK_seed
#print axioms halfK_atom
#print axioms halfGamma_eq
#print axioms halfGamma_at
#print axioms halfK_product
#print axioms halfK_double
end ADM.Quantum.Half
