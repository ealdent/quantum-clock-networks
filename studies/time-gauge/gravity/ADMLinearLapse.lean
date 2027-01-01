import ADMLocalLapse

/-! # Linearity in a prescribed or field-dependent lapse -/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000
variable (u : Interaction) (Λ : ℝ) (N M : R) (c : ℝ) (z : Q)

private theorem kin_combine (F : Poly L) :
    Poly.ev (region.calculus.value z) (Poly.kin (normal u Λ (c • N + M)).N F) =
    c * Poly.ev (region.calculus.value z) (Poly.kin (normal u Λ N).N F) +
    Poly.ev (region.calculus.value z) (Poly.kin (normal u Λ M).N F) := by
  induction F with
  | lit | atom => simp
  | add f g h k => rw [Poly.ev_kin_add, Poly.ev_kin_add, Poly.ev_kin_add, h, k]; ring
  | mul f g h k =>
    simp only [Poly.ev_kin_mul, h, k, ((normal u Λ (c • N + M)).sym z).gamma_value,
      ((normal u Λ N).sym z).gamma_value, ((normal u Λ M).sym z).gamma_value,
      normal_A, kernel_add, kernel_scale, map_add, map_smul, smul_eq_mul]
    ring

private theorem potential_combine :
    region.calculus.value z (normal u Λ (c • N + M)).U =
      c * region.calculus.value z (normal u Λ N).U +
        region.calculus.value z (normal u Λ M).U := by
  simp only [value_potential, Metric.potential, Metric.H, integral, add_mul,
    smul_mul_assoc, map_add, map_smul, smul_eq_mul]

theorem H_combine :
    H u Λ (c • N + M) = c • H u Λ N + H u Λ M := by
  apply LinearMap.ext
  intro ψ
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  apply Subtype.ext
  funext q
  simp only [H, LinearMap.add_apply, LinearMap.smul_apply, Calculus.H_wave]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
    Domain.wave, Domain.amp, Poly.H, Poly.ev_add, Poly.ev_mul, Poly.ev_lit, Poly.ev_atom,
    kin_combine, potential_combine, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
  ring

theorem H_add : H u Λ (N + M) = H u Λ N + H u Λ M := by
  simpa only [one_smul] using H_combine u Λ N M 1

theorem H_zero : H u Λ 0 = 0 := by
  have h := H_add u Λ 0 0
  rw [zero_add] at h
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext q
  have e := congrArg (fun T : Module.End ℂ Wave => (T ψ).val q) h
  change (H u Λ 0 ψ).val q = (H u Λ 0 ψ).val q + (H u Λ 0 ψ).val q at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem H_smul : H u Λ (c • N) = c • H u Λ N := by
  simpa only [add_zero, H_zero] using H_combine u Λ N 0 c


def prescribedH : R →ₗ[ℝ] Module.End ℂ Wave where
  toFun := H u Λ
  map_add' := H_add u Λ
  map_smul' := fun r n => H_smul u Λ n r

theorem localH_add (a b : L) :
    localH u Λ (a + b) = localH u Λ a + localH u Λ b := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext q
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, localH_at, map_add, H_add]

theorem localH_smul (a : L) :
    localH u Λ (c • a) = c • localH u Λ a := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext q
  simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    localH_at, map_smul, H_smul]

def linearH : L →ₗ[ℝ] Module.End ℂ Wave where
  toFun := localH u Λ
  map_add' := localH_add u Λ
  map_smul' := localH_smul u Λ

#print axioms H_combine
#print axioms H_zero
#print axioms localH_add
#print axioms localH_smul
end ADM.Quantum
