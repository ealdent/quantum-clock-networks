import SplitClockTrace

/-! # The two neighboring tests of the weak stationarity equation -/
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

def advanced (J : Poly β κ → H) (B : ℕ → Op β κ) (V : ℝ)
    (T : ∀ j, H →ₗ[ℂ] K j) (u : Poly β κ) (k j : ℕ) :=
  T j (J (B j (rung (B j) V u k)))

theorem raised (hJ : Realizes J) (u : Poly β κ) (k j : ℕ) :
    advanced J B V T u (k+1) j =
      images J B V T u (k+2) j + coeff V k • images J B V T u k j := by
  unfold images advanced
  rw [rung,J_sub hJ,J_smul hJ,map_sub,map_smul,sub_add_cancel]

theorem coeff_re (V : ℝ) (k : ℕ) (z : ℂ) :
    (coeff V k * z).re = ((k:ℝ)+1) * V * z.re := by
  simp [coeff,Complex.mul_re]


theorem diagonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : E) :
    (⟪u,u⟫_ℂ).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem lower (hJ : Realizes J) (hp : 0 < V) (u : Poly β κ) (k j : ℕ) :
    (⟪advanced J B V T u k j,images J B V T u (k+1) j⟫_ℂ).re /
      (V * Hermite.weight V k) =
      ((k:ℝ)+1) * d V (images J B V T u) (k+1) j + c V (images J B V T u) k j := by
  have hw := weight_pos hp k
  rw [d,weight_succ V k]
  have he : ((k:ℝ)+1) * (‖images J B V T u (k+1) j‖^2 /
      (((k:ℝ)+1)*V*Hermite.weight V k)) =
       ‖images J B V T u (k+1) j‖^2 / (V*Hermite.weight V k) := by field_simp
  rw [he]
  cases k with
  | zero =>
    change (⟪images J B V T u 1 j, images J B V T u 1 j⟫_ℂ).re / _ = _
    rw [diagonal,c,add_zero]
  | succ k =>
    rw [raised hJ,inner_add_left,inner_smul_left,real_coeff,Complex.add_re,
      diagonal,coeff_re,add_div,c]
    have h0 := weight_pos hp k
    rw [weight_succ V k]
    field_simp

theorem upper (hJ : Realizes J) (hp : 0 < V) (u : Poly β κ) (k j : ℕ) :
    (⟪images J B V T u k j,advanced J B V T u (k+1) j⟫_ℂ).re /
      (V * Hermite.weight V k) =
      c V (images J B V T u) (k+1) j + ((k:ℝ)+1) * d V (images J B V T u) k j := by
  rw [raised hJ,inner_add_right,inner_smul_right,Complex.add_re,coeff_re,diagonal,
    add_div,c,d]
  have hw := weight_pos hp k
  field_simp

#print axioms raised
#print axioms coeff_re
#print axioms diagonal
#print axioms lower
#print axioms upper

end ADM.Split.Clock
