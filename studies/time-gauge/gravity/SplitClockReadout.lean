import SplitClockConstraint
import SplitSlice

/-! # Success probabilities for arbitrary clock events and pure readouts -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
open Escape Hermite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    {J : Poly β κ → H} {T : ∀ j, H →ₗ[ℂ] K j}

/-- Unnormalized conditioned quadratic form, dominated by the marginal for
every clock effect between zero and the identity. -/
def Below (T : ∀ j, H →ₗ[ℂ] K j) (q : ℕ → H → ℝ) : Prop :=
  ∀ j w, 0 ≤ q j w ∧ q j w ≤ ‖T j w‖^2

theorem Below.effect {E : ∀ j, K j → K j}
    (hE : ∀ j w, 0 ≤ (⟪w,E j w⟫_ℂ).re ∧ (⟪w,E j w⟫_ℂ).re ≤ ‖w‖^2) :
    Below T (fun j w => (⟪T j w,E j (T j w)⟫_ℂ).re) := fun j w => hE j (T j w)

theorem Below.readout {c : ∀ j, K j} (hc : ∀ j, ‖c j‖ ≤ 1) :
    Below T (fun j w => ‖⟪c j,T j w⟫_ℂ‖^2) := by
  intro j w
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ _⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc j))

variable {q : ℕ → H → ℝ} {w : ℕ → H} {v : H} {p : ℕ → ℝ}

/-- Zero joint probability with any convergent target, even for moving
clock events of unbounded rank. -/
theorem Below.zero (hq : Below T q)
    (ht : Tendsto (fun j => ‖T j (w j)‖) atTop (𝓝 0)) :
    Tendsto (fun j => q j (w j)) atTop (𝓝 0) :=
  squeeze_zero (fun j => (hq j _).1) (fun j => (hq j _).2) (by simpa using ht.pow 2)

/-- If success guarantees a nonvanishing conditional fidelity with the
target, then success itself has vanishing probability. -/
theorem Below.rare (hq : Below T q)
    (ht : Tendsto (fun j => ‖T j (w j)‖) atTop (𝓝 0))
    (hp : ∀ j, 0 ≤ p j) {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ᶠ j in atTop, p j * δ ≤ q j (w j)) :
    Tendsto p atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall hp)
    (hl.mono fun _ hj => (le_div_iff₀ hd).mpr hj) (by simpa using (hq.zero ht).div_const δ)

theorem success {c : ∀ j, K j} {a : ℕ → ℂ}
    (hc : ∀ j, ‖c j‖ ≤ 1) (hw : ∀ j, ‖w j‖ = 1)
    (ht : Tendsto (fun j => ‖T j (w j)‖) atTop (𝓝 0))
    (hy : ∀ j x, ⟪c j,T j x⟫_ℂ = a j * ⟪w j,x⟫_ℂ) :
    Tendsto (fun j => ‖a j‖^2) atTop (𝓝 0) := by
  simpa only [hy,inner_self_eq_norm_sq_to_K,hw,RCLike.ofReal_one,one_pow,mul_one]
    using (Below.readout hc).zero ht

#print axioms Below.effect
#print axioms Below.readout
#print axioms Below.zero
#print axioms Below.rare
#print axioms success

end ADM.Split.Clock
