import ADMQuantumAlgebra
import EvalKin

/-! # Smearing the normal with a local field

The lapse is multiplied into the density before integration and sits
to the left of the momentum operators. Its variation is retained
when another generator acts. At one configuration the operator acts
just as if the lapse had been frozen there.
-/
noncomputable section
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace ADM.Quantum
variable (u : Interaction) (Λ : ℝ) (a b : L) (N M : R) (z : Q)
variable (v p : Fields J)

theorem scale_kernel :
    (kernel N).A z p = Contact.fieldMult J N ((kernel 1).A z p) := by
  rw [kernel_A, kernel_A, Symbol.A_lapse]
  funext j
  cases j <;> rfl

theorem scale_kernel_diff :
    (kernel N).dA z v p = Contact.fieldMult J N ((kernel 1).dA z v p) := by
  rw [kernel_dA, kernel_dA, Symbol.dA_lapse]
  funext j
  cases j <;> rfl

def lapseKernel : region.Kernel where
  act f i := a * ((kernel 1).act f i)
  A q := (kernel (region.read q a)).A q
  dA q h r := (kernel (region.read q a)).dA q h r + (kernel (region.velocity q a h)).A q r
  sym q := (kernel (region.read q a)).sym q
  read q f := by
    rw [scale_kernel, ← (kernel 1).read]
    funext i
    exact map_mul (region.read q) _ _
  diff q f h := by
    rw [scale_kernel_diff, scale_kernel (region.velocity q a h), scale_kernel (region.read q a),
      ← (kernel 1).read]
    funext i
    change region.velocity q (a * ((kernel 1).act f i)) h = _
    have e := congrFun ((kernel 1).diff q f h) i
    change region.velocity q ((kernel 1).act f i) h = _ at e
    rw [Region.velocity_mul, e]
    simp only [Pi.add_apply, Contact.fieldMult_apply, Region.atPoint, mul_add]
    ring


def energyDensity : L := metric.energy u.localState.rest (minimal Λ)

def localNormal : region.calculus.Normal :=
  region.normal (lapseKernel a) (a * energyDensity u Λ)

def localH : Module.End ℂ Wave := Calculus.H region.locality (localNormal u Λ a)

theorem local_value :
    region.calculus.value z (localNormal u Λ a).U =
      region.calculus.value z (normal u Λ (region.read z a)).U := by
  apply congrArg avg
  change region.read z (a * energyDensity u Λ) =
    region.read z (region.constant (region.read z a) * energyDensity u Λ)
  rw [map_mul, map_mul, Region.read_const]

theorem local_kin (F : Poly L) :
    region.calculus.val z (Poly.kin (localNormal u Λ a).N F) =
      region.calculus.val z (Poly.kin (normal u Λ (region.read z a)).N F) := by
  unfold Calculus.val
  rw [← Poly.evalKin_eq, ← Poly.evalKin_eq]
  suffices (fun x y => region.calculus.value z ((localNormal u Λ a).N x y)) =
      (fun x y => region.calculus.value z ((normal u Λ (region.read z a)).N x y)) by
    rw [this]
  funext x y
  rw [((localNormal u Λ a).sym z).on_atom, ((normal u Λ (region.read z a)).sym z).on_atom]
  rfl


theorem localH_at (ψ : Wave) :
    (localH u Λ a ψ).val z = (H u Λ (region.read z a) ψ).val z := by
  obtain ⟨F,G,rfl⟩ := Domain.cases _ ψ
  rw [localH, H, Calculus.H_wave, Calculus.H_wave]
  have e (p : Poly L) := local_kin u Λ a z p
  unfold Calculus.val at e
  simp only [Domain.wave, Domain.amp, Poly.H, Poly.ev_add, Poly.ev_mul, Poly.ev_lit,
    Poly.ev_atom, e, local_value]

theorem localH_const : localH u Λ (region.constant N) = H u Λ N := by
  ext ψ z
  all_goals rw [localH_at, Region.read_const]

theorem local_derivative :
    pairing (region.mom z (localNormal u Λ a).U) v =
      pairing (region.mom z (normal u Λ (region.read z a)).U) v +
        region.calculus.value z (normal u Λ (region.velocity z a v)).U := by
  change pairing (region.mom z (a * energyDensity u Λ)) v =
    pairing (region.mom z (region.constant (region.read z a) * energyDensity u Λ)) v +
      avg (region.read z (region.constant (region.velocity z a v) * energyDensity u Λ))
  rw [← region.euler, ← region.euler, Region.velocity_mul, Region.velocity_mul,
    Region.velocity_const, zero_mul, zero_add, Region.read_const, map_mul (region.read z), Region.read_const,
    map_add, add_comm]

theorem local_dA (r : Fields J) :
    (localNormal u Λ a).dA z v p r =
      (normal u Λ (region.read z a)).dA z v p r +
      pairing p ((kernel (region.velocity z a v)).A z r) :=
  map_add (pairing p) _ _

theorem local_A : (localNormal u Λ a).A z = (kernel (region.read z a)).A z := rfl

theorem normal_A : (normal u Λ N).A z = (kernel N).A z := rfl

theorem kernel_add : (kernel (N + M)).A z p = (kernel N).A z p + (kernel M).A z p := by
  rw [scale_kernel (N+M), scale_kernel N, scale_kernel M]
  funext j
  exact add_mul _ _ _

theorem kernel_scale (c : ℝ) : (kernel (c • N)).A z p = c • (kernel N).A z p := by
  rw [scale_kernel (c • N), scale_kernel N]
  funext j
  exact smul_mul_assoc _ _ _

#print axioms scale_kernel_diff
#print axioms lapseKernel
#print axioms localH_at
#print axioms localH_const
#print axioms local_derivative
#print axioms local_dA
end ADM.Quantum
