import SplitClockMarginal

/-! # Marginal escape for the original gravitational normal and a general clock -/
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

variable {L : ∀ j, Poly β κ → K j} {r s : ℕ → ℝ}

/-- Weak joint constraint in the original units. L models the negative of
the conjugate clock generator on the range of T. No norm bound on L. -/
structure Constraint (J : Poly β κ → H) (B : ℕ → Op β κ) (T : ∀ j, H →ₗ[ℂ] K j)
    (L : ∀ j, Poly β κ → K j) (r : ℕ → ℝ) : Prop where
  symmetry : ∀ j u v, ⟪L j u,T j (J v)⟫_ℂ = ⟪T j (J u),L j v⟫_ℂ
  residual : ∀ j u, ‖T j (J (B j u)) - L j u‖ ≤ r j * ‖J u‖
  nonneg : ∀ j, 0 ≤ r j

theorem Constraint.of_exact
    (hl : ∀ j u v, ⟪T j (J (B j u)),T j (J v)⟫_ℂ = ⟪T j (J u),T j (J (B j v))⟫_ℂ) :
    Constraint J B T (fun j u => T j (J (B j u))) (fun _ => 0) :=
  ⟨hl,by simp,fun _ => le_rfl⟩

theorem Constraint.scaled (hc : Constraint J B T L r) (hJ : Realizes J)
    (hsp : ∀ j, 0 < s j) (hr : Tendsto (fun j => r j / s j) atTop (𝓝 0)) :
    Coupled J (rescale s B) T (fun j u => (s j:ℂ)⁻¹ • L j u) where
  symmetry j u v := by
    rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,hc.symmetry]
  residual p hp := by
    obtain ⟨C,hC⟩ := hp
    refine squeeze_zero' (g:=fun j => r j / s j * C)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hr.mul_const C)
    filter_upwards [hC] with j hj
    rw [rescale,LinearMap.smul_apply,J_smul hJ,map_smul,← smul_sub,norm_smul,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hsp j)]
    calc
      _ ≤ (s j)⁻¹ * (r j * C) := by
        gcongr
        · exact inv_nonneg.mpr (hsp j).le
        exact (hc.residual _ _).trans (mul_le_mul_of_nonneg_left hj (hc.nonneg _))
      _ = _ := by ring

theorem Constraint.escape (hc : Constraint J B T L r) (hJ : Realizes J)
    (h : GaussianMoments (rescale s B) V) (hs : Energy.Symmetric B)
    (hp : 0 < V) (hsp : ∀ j, 0 < s j) (hr : Tendsto (fun j => r j / s j) atTop (𝓝 0))
    (ht : ∀ j, Slices (T j)) {w : ℕ → H} {v : H} (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => ‖T j (w j)‖) atTop (𝓝 0) :=
  moving_marginal hJ h (symmetric_rescale hs _) hp ht ((hc.scaled hJ hsp hr).ward ht) hv

open SplitADM Moment

theorem normal_marginal {J : CellPoly → H} {f : R}
    {L : ∀ j, CellPoly → K j}
    (hf : f ≠ 0) (hJ : Realizes J) (ht : ∀ j, Slices (T j))
    (hc : Constraint J (W.action (normal f)) T L r)
    (hr : Tendsto (fun j => r j / speed j) atTop (𝓝 0))
    {w : ℕ → H} {v : H} (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => ‖T j (w j)‖) atTop (𝓝 0) :=
  hc.escape hJ (normal_limit f) (W.symmetric _) (variance_pos hf) speed_pos hr ht hv

#print axioms Constraint.of_exact
#print axioms Constraint.scaled
#print axioms Constraint.escape
#print axioms normal_marginal

end ADM.Split.Clock
