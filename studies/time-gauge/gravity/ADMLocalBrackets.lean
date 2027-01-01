import ADMLocalLapse

/-! # Structure functions with phase-space-dependent lapse factors

For a local smearing, variation of the coefficient contributes to both
terms in the constraint. A common ultralocal weight cancels those
two corrections separately in the antisymmetric bracket.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable (u : Interaction) (Λ : ℝ) (a b : L) (N M : R) (z : Q)

def localShift : region.calculus.Shift :=
  region.shift (pack (Symbol.v metric scalar (metric.metricShift a b)))

theorem localShift_X :
    (localShift a b).X z = (deform (region.read z a) (region.read z b)).X z := by
  rw [deform_X]
  let Y := metric.metricShift a b
  let Z := (g z).metricShift (region.read z a) (region.read z b)
  have he (i : I) : region.read z (Y i) = Z i := by
    simp only [Y, Z, Metric.metricShift, applyVec, Metric.wedge, grad, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub, Region.read_space, read_b]
  funext j
  rcases j with _ | ⟨i,k⟩
  · change region.read z (region.space.dir Y scalar) = chart.dir Z (phi z)
    simp only [Electric.Chart.dir, map_sum, map_mul, Region.read_space, read_scalar, he]
  · change region.read z (lie region.space Y metric.q i k) = lie chart Z (g z).q i k
    simp only [lie, map_sum, map_mul, map_add, Region.read_space, read_q, he]

def Compatible : Prop :=
  ∀ q p, region.velocity q a ((kernel (region.read q b)).A q p) =
    region.velocity q b ((kernel (region.read q a)).A q p)

def Ultralocal (w : L) : Prop := ∀ q f v,
  region.velocity q w (Contact.fieldMult J f v) = f * region.velocity q w v


theorem common_weight {w : L} (hw : Ultralocal w) :
    Compatible (region.constant N * w) (region.constant M * w) := by
  intro q p
  rw [Region.velocity_mul, Region.velocity_const, zero_mul, zero_add, Region.velocity_mul,
    Region.velocity_const, zero_mul, zero_add]
  simp only [map_mul, Region.read_const]
  rw [scale_kernel (M * region.read q w), scale_kernel (N * region.read q w), hw, hw]
  ring

theorem local_HH (hc : Compatible a b) :
    localH u Λ a * localH u Λ b - localH u Λ b * localH u Λ a =
      Complex.I • Calculus.D (localShift a b) := by
  refine Calculus.HH region.locality (localNormal u Λ a) (localNormal u Λ b) (localShift a b) ?_ ?_
  · intro q F G K
    rw [local_dA, local_dA, local_A, local_A, hc]
    have e := highest_order u Λ (region.read q a) (region.read q b) q F G K
    rw [normal_A, normal_A] at e
    exact congrArg (· + _) e
  · intro q F
    have e := cross u Λ (region.read q a) (region.read q b) q F
    change 2 * (pairing (region.mom q (localNormal u Λ a).U)
        ((localNormal u Λ b).A q (region.mom q F)) -
      pairing (region.mom q (localNormal u Λ b).U)
        ((localNormal u Λ a).A q (region.mom q F))) = _
    rw [local_derivative, local_derivative, local_A, local_A, hc,
      add_sub_add_right_eq_sub, localShift_X]
    exact e


theorem common_HH {w : L} (hw : Ultralocal w) :
    localH u Λ (region.constant N * w) * localH u Λ (region.constant M * w) -
    localH u Λ (region.constant M * w) * localH u Λ (region.constant N * w) =
      Complex.I • Calculus.D (localShift (region.constant N * w) (region.constant M * w)) :=
  local_HH u Λ _ _ (common_weight N M hw)

#print axioms localShift_X
#print axioms common_weight
#print axioms local_HH
#print axioms common_HH
end ADM.Quantum
