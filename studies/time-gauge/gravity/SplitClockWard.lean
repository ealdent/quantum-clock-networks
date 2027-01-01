import SplitEscape
import SplitSliceBase

/-! # Weak stationarity of a gravitational marginal from the joint clock constraint -/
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

theorem J_sub (hJ : Realizes J) (u v : Poly β κ) : J (u-v) = J u - J v := by
  apply ext_inner_right ℂ
  intro w
  rw [test_sub hJ,inner_sub_left]

theorem J_smul (hJ : Realizes J) (r : ℂ) (u : Poly β κ) : J (r • u) = r • J u := by
  apply ext_inner_right ℂ
  intro w
  rw [hJ.scale_test,inner_smul_left]

def Regular (J : Poly β κ → H) (p : ℕ → Poly β κ) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in atTop, ‖J (p j)‖ ≤ C

/-- Stationarity on bounded test pairs, including pairs that move with j. -/
def Ward (J : Poly β κ → H) (B : ℕ → Op β κ) (T : ∀ j, H →ₗ[ℂ] K j) : Prop :=
  ∀ p q, Regular J p → Regular J q →
    Tendsto (fun j =>
      ⟪T j (J (B j (p j))),T j (J (q j))⟫_ℂ -
      ⟪T j (J (p j)),T j (J (B j (q j)))⟫_ℂ) atTop (𝓝 0)

/-- L is the image under the signed clock generator on the actual slice range.
Symmetry is required only on that range. -/
structure Coupled (J : Poly β κ → H) (B : ℕ → Op β κ) (T : ∀ j, H →ₗ[ℂ] K j)
    (L : ∀ j, Poly β κ → K j) : Prop where
  symmetry : ∀ j u v, ⟪L j u,T j (J v)⟫_ℂ = ⟪T j (J u),L j v⟫_ℂ
  residual : ∀ p, Regular J p → Tendsto (fun j => ‖T j (J (B j (p j))) - L j (p j)‖)
    atTop (𝓝 0)

theorem vanish {p q : ∀ j, K j}
    (hp : Tendsto (fun j => ‖p j‖) atTop (𝓝 0))
    (hq : ∃ D : ℝ, ∀ᶠ j in atTop, ‖q j‖ ≤ D) :
    Tendsto (fun j => ⟪p j,q j⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hq
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g:=fun j => ‖p j‖ * D)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hp.mul_const D))
  filter_upwards [hD] with j hj
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))

theorem sliced (ht : ∀ j, Slices (T j)) {p : ℕ → Poly β κ} (hp : Regular J p) :
    ∃ D : ℝ, ∀ᶠ j in atTop, ‖T j (J (p j))‖ ≤ D := by
  obtain ⟨D,hD⟩ := hp
  exact ⟨D,hD.mono fun j hj => ((ht j).contraction _).trans hj⟩

theorem Coupled.ward {L : ∀ j, Poly β κ → K j} (h : Coupled J B T L)
    (ht : ∀ j, Slices (T j)) : Ward J B T := by
  intro p q hp hq
  have a := vanish (h.residual p hp) (sliced ht hq)
  have b := (Complex.continuous_conj.tendsto _).comp (vanish (h.residual q hq) (sliced ht hp))
  simpa only [Function.comp_def,inner_conj_symm,inner_sub_left,map_sub,
    h.symmetry,map_zero,sub_sub_sub_cancel_right,sub_zero] using a.sub b

#print axioms J_sub
#print axioms J_smul
#print axioms vanish
#print axioms sliced
#print axioms Coupled.ward

end ADM.Split.Clock
