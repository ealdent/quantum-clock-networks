import HalfLapseWeight

/-!
# The exact operator brackets with a density lapse

The structure function is placed inside the local Lie derivative,
so its spatial derivatives are retained. Both commutators act on
the full complex space of polynomial waves.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000
variable (u : Interaction) (Λ : ℝ) (F : L) (N M : R) (X : Vec R)

/-- Smearing with an arbitrary fixed local coefficient F. -/
def weightedH : R →ₗ[ℝ] Module.End ℂ Wave where
  toFun f := localH u Λ (region.constant f * F)
  map_add' a b := by rw [map_add,add_mul,localH_add]
  map_smul' c a := by
    have e : region.constant (c • a) * F = c • (region.constant a * F) := by
      apply region.extForm
      intro z
      rw [map_mul,Region.read_const,map_smul,map_mul,Region.read_const,smul_mul_assoc]
    rw [e,localH_smul]
    rfl

theorem weightedH_at (z : Q) (ψ : Wave) :
    (weightedH u Λ F N ψ).val z =
      (H u Λ (N * region.read z F) ψ).val z := by
  change (localH u Λ (region.constant N * F) ψ).val z = _
  rw [localH_at,map_mul,Region.read_const]

theorem scale_shift {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A}
    (m : Metric C) (a b f : A) :
    m.metricShift (a*f) (b*f) = f^2 • m.metricShift a b := by
  rw [Metric.metricShift,Metric.metricShift,← apply_mul]
  apply congrArg (applyVec m.b)
  funext i
  simp only [Metric.wedge,grad_mul,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

def shiftBy (B : L) (a b : R) : region.calculus.Shift :=
  region.shift (pack (Symbol.v metric scalar
    (fun i => B * metric.metricShift (region.constant a) (region.constant b) i)))

theorem local_shift :
    localShift (region.constant N * F) (region.constant M * F) = shiftBy (F^2) N M := by
  rw [localShift,scale_shift]
  rfl

theorem shift_square (z : Q) :
    (shiftBy (F^2) N M).X z =
      pack (Symbol.v (g z) (phi z) (region.read z F ^ 2 • (g z).metricShift N M)) := by
  rw [← local_shift,localShift_X,deform_X,map_mul,map_mul,Region.read_const,
    Region.read_const,scale_shift]

theorem weighted_HH (h : Ultralocal F) :
    weightedH u Λ F N * weightedH u Λ F M - weightedH u Λ F M * weightedH u Λ F N =
      Complex.I • Calculus.D (shiftBy (F^2) N M) := by
  rw [← local_shift]
  exact common_HH u Λ N M h

theorem weighted_DH {r : ℝ} (h : DensityFactor F r) :
    D X * weightedH u Λ F N - weightedH u Λ F N * D X =
      Complex.I • weightedH u Λ F (rate r X N) :=
  local_DH u Λ (h.transport X N)

theorem halfH_add : halfH u Λ (N+M) = halfH u Λ N + halfH u Λ M :=
  map_add (weightedH u Λ factor) N M

theorem halfH_smul (c : ℝ) : halfH u Λ (c • N) = c • halfH u Λ N :=
  map_smul (weightedH u Λ factor) c N

theorem halfH_zero : halfH u Λ 0 = 0 := map_zero (weightedH u Λ factor)

theorem half_HH :
    halfH u Λ N * halfH u Λ M - halfH u Λ M * halfH u Λ N =
      Complex.I • Calculus.D (shiftBy metric.w N M) := by
  have h := weighted_HH u Λ factor N M factor_ultra
  rw [factor_sq] at h
  exact h

theorem half_DH :
    D X * halfH u Λ N - halfH u Λ N * D X =
      Complex.I • halfH u Λ (chart.dir X N + (1/2:ℝ) • (chart.div X * N)) :=
  weighted_DH u Λ factor N X factor_density

def wholeH (u : Interaction) (Λ : ℝ) (N : R) : Module.End ℂ Wave :=
  localH u Λ (region.constant N * metric.w)

theorem wholeH_at (z : Q) (ψ : Wave) :
    (wholeH u Λ N ψ).val z = (H u Λ (N * (g z).w) ψ).val z := by
  rw [wholeH,localH_at,map_mul,Region.read_const,read_w]

theorem wholeH_add : wholeH u Λ (N+M) = wholeH u Λ N + wholeH u Λ M :=
  map_add (weightedH u Λ metric.w) N M

theorem wholeH_smul (c : ℝ) : wholeH u Λ (c • N) = c • wholeH u Λ N :=
  map_smul (weightedH u Λ metric.w) c N

theorem whole_HH :
    wholeH u Λ N * wholeH u Λ M - wholeH u Λ M * wholeH u Λ N =
      Complex.I • Calculus.D (shiftBy (metric.w^2) N M) :=
  weighted_HH u Λ metric.w N M reciprocal_density.ultra

theorem whole_DH :
    D X * wholeH u Λ N - wholeH u Λ N * D X =
      Complex.I • wholeH u Λ (chart.dir X N + chart.div X * N) := by
  have h := weighted_DH u Λ metric.w N X reciprocal_density
  rw [rate,one_smul] at h
  exact h

#print axioms weightedH
#print axioms weightedH_at
#print axioms scale_shift
#print axioms shift_square
#print axioms weighted_HH
#print axioms weighted_DH
#print axioms halfH_add
#print axioms halfH_smul
#print axioms half_HH
#print axioms half_DH
#print axioms wholeH_at
#print axioms whole_HH
#print axioms whole_DH
end ADM.Quantum.Half
