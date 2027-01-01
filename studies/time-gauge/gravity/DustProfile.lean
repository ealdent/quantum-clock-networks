import DustGenerators
import DustIntegrability
import DustSeries
import DustWeightCurve

/-! # A metric wave at a formal dust profile

The n-th coefficient is a function on the entire configuration space.
All derivatives along real profile curves are ordinary derivatives of
each coefficient, tested by evaluation at any fixed configuration.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def sample (z : Q) : Wave →ₗ[ℝ] ℂ where
  toFun ψ := ψ.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_apply (z : Q) (ψ : Wave) : sample z ψ = ψ.val z := rfl

theorem sample_separates (p q : Wave) (h : ∀ z, sample z p = sample z q) : p = q :=
  Subtype.ext (funext h)

variable (u : Interaction) (Λ : ℝ) (T f : R)
abbrev Op := Module.End ℝ Wave

/-- Coefficients of the generator in a prescribed clock direction. -/
def push (n : ℕ) : Op := gen u Λ (region.constant f * weight (B T) n)

/-- The radial generator changes with both its direction and its weight. -/
def slope (n : ℕ) : Op :=
  gen u Λ (region.constant f * weight (B T) n + region.constant T * dw T f n)

def history (p₀ : Wave) := radial (push u Λ T T) p₀

def change (p₀ : Wave) := response (push u Λ T T) p₀ (slope u Λ T f)

theorem radial_curve_gen (n : ℕ) :
    Curve (fun r : ℝ => push u Λ (T + r • f) (T + r • f) n) (slope u Λ T f n) := by
  have ha : Curve (fun r : ℝ => region.constant (T + r • f)) (region.constant f) :=
    Curve.map (V := R) (W := L) (Curve.line T f) region.constant.toLinearMap
  have hb := Curve.mul (A := L) ha (weight_curve T f n)
  have h := Curve.map (V := L) (W := Op) hb (gen u Λ)
  apply h.congr (fun _ => rfl)
  simp only [zero_smul, add_zero]
  rfl

variable (p₀ : Wave)

theorem history_curve (n : ℕ) :
    Curve (fun r : ℝ => history u Λ (T + r • f) p₀ n) (change u Λ T f p₀ n) :=
  radial_curve _ _ _ (fun r : ℝ => push u Λ (T + r • f) (T + r • f))
    (by simp only [zero_smul, add_zero]) (radial_curve_gen u Λ T f) n

theorem history_derivative (n : ℕ) (z : Q) :
    HasDerivAt (fun r : ℝ => (history u Λ (T + r • f) p₀ n).val z)
      ((change u Λ T f p₀ n).val z) 0 :=
  (history_curve u Λ T f p₀ n).complex (sample z)

theorem spatial_gen (X : Vec R) (n : ℕ) (ψ : Wave) :
    spatial X (push u Λ T T n ψ) =
      push u Λ T T n (spatial X ψ) - slope u Λ T (chart.dir X T) n ψ :=
  transport_gen u Λ ((Transport.const T).mul (weight_transport T X n)) ψ


def Invariant (v : Wave) : Prop := ∀ X, spatial X v = 0

theorem spatial_history (h₀ : Invariant p₀) (X : Vec R) (n : ℕ) :
    spatial X (history u Λ T p₀ n) = -change u Λ T (chart.dir X T) p₀ n :=
  DustSeries.transport _ _ _ (spatial X) (h₀ X) (spatial_gen u Λ T X) n

theorem spatial_equation (h₀ : Invariant p₀) (X : Vec R) (n : ℕ) (z : Q) :
    HasDerivAt (fun r : ℝ => (history u Λ (T + r • chart.dir X T) p₀ n).val z)
      (-(spatial X (history u Λ T p₀ n)).val z) 0 := by
  rw [spatial_history u Λ T p₀ h₀]
  simpa only [Submodule.coe_neg, Pi.neg_apply, neg_neg] using
    history_derivative u Λ T (chart.dir X T) p₀ n z

#print axioms radial_curve_gen
#print axioms history_derivative
#print axioms spatial_gen
#print axioms spatial_equation
end ADM.Quantum.Dust
