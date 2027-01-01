import GowdyVolumeFlow
import GowdyProductKernel

/-! # Repeated vacuum compression on the signed scale line

Each step advances by one over m, then retains the vacuum component.
All locality and approximation assertions are made almost everywhere
for each test packet, with no preferred representatives.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVZeno
open History MeasureTheory Filter ArealWindow VolumeFlow
open ArealFourier (fourier tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def P (Ω : E) : Kin E →L[ℂ] Kin E :=
  Lift ((innerSL ℂ Ω).smulRight Ω)

def compressed (U : ℝ → ℝ → Product.Op (Kin E)) (Ω : E) (m : ℕ) : ℕ → Kin E → Kin E
  | 0, x => x
  | n+1, x => P Ω (U ((n:ℝ)/m) (((n+1:ℕ):ℝ)/m) (compressed U Ω m n x))

def factor (d : ℝ → ℝ) (H : ℕ → ℝ) (L : ℝ → ℝ → ℂ) (m : ℕ) (a b k : ℝ) : ℂ :=
  L b k * conj (L a k) * Weyl.phase (-(k * ((d b - d a) * H m)))

def Locality (U : ℝ → ℝ → Product.Op (Kin E)) : Prop :=
  ∀ a b (x : Kin E), ∀ᵐ k : ℝ, x k = 0 → U a b x k = 0

def Step (U : ℝ → ℝ → Product.Op (Kin E)) (Ω : E) (K C : ℝ)
    (d : ℝ → ℝ) (H : ℕ → ℝ) (L : ℝ → ℝ → ℂ) : Prop :=
  ∀ {a b : ℝ} {m : ℕ}, 0 ≤ a → a < b → b ≤ 1 → 0 < m → b-a ≤ 1/(m:ℝ) →
    ∀ x : Kin E, ∀ᵐ k : ℝ, |k| ≤ K → ∀ z : ℂ, x k = z • Ω →
    ‖⟪Ω,U a b x k⟫_ℂ - factor d H L m a b k * z‖ ≤ C / m * ‖z‖

def Causal [CompleteSpace E] (U : ℝ → ℝ → Product.Op (Kin E)) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → ∀ (c : ℝ) (x : Kin E),
    ‖left c (fourier (U a b x))‖ ≤ ‖left c (fourier x)‖

theorem P_ae (Ω : E) (x : Kin E) :
    ∀ᵐ k : ℝ, P Ω x k = ⟪Ω,x k⟫_ℂ • Ω :=
  lift_ae ((innerSL ℂ Ω).smulRight Ω) x

theorem partition {m n : ℕ} (hm : 0 < m) (hn : n+1 ≤ m) :
    0 ≤ (n:ℝ)/m ∧ (n:ℝ)/m < ((n+1:ℕ):ℝ)/m ∧ ((n+1:ℕ):ℝ)/m ≤ 1 ∧
    ((n+1:ℕ):ℝ)/m - (n:ℝ)/m ≤ 1/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨by positivity, (div_lt_div_iff_of_pos_right hp).mpr ?_,
    (div_le_one hp).mpr (Nat.cast_le.mpr hn), ?_⟩
  · exact Nat.cast_lt.mpr n.lt_succ_self
  · rw [← sub_div, Nat.cast_succ, add_sub_cancel_left]

#print axioms P
#print axioms compressed
#print axioms factor
#print axioms Locality
#print axioms Step
#print axioms Causal
#print axioms P_ae
#print axioms partition

end ADM.Gowdy.VolumeUVZeno
