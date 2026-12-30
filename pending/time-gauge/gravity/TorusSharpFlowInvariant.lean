import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.ODE.Gronwall

/-! # Closed invariant subspaces for linear time-dependent equations -/
noncomputable section
namespace ADM.Quantum.Sharp
open Set
open scoped NNReal
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A positive operator norm bound descends to the quotient by an invariant subspace. -/
private theorem quotient_lipschitz (G : Submodule ℝ V) (L : V →L[ℝ] V)
    (h : G ≤ G.comap L.toLinearMap) {K : ℝ≥0} (hK : 0 < (K : ℝ)) (hL : ‖L‖ ≤ (K : ℝ)) :
    LipschitzWith K (G.mapQ G L.toLinearMap h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← div_le_iff₀' hK]
  apply (QuotientAddGroup.le_norm_iff (S := G.toAddSubgroup) (x := x - y)).2
  intro z hz
  rw [← hz, div_le_iff₀' hK]
  exact (Submodule.Quotient.norm_mk_le G (L z)).trans (L.le_of_opNorm_le hL z)

/-- Project the trajectory to the quotient. On each bounded time interval the induced
equation is uniformly Lipschitz, so its solution through zero is zero in both directions. -/
theorem mem_of_invariant_ode (G : Submodule ℝ V) (hG : IsClosed (G : Set V))
    (L : ℝ → V →L[ℝ] V) (hL : Continuous L)
    (hinv : ∀ t : ℝ, ∀ v ∈ G, L t v ∈ G)
    {z : ℝ → V} (hz : ∀ t, HasDerivAt z (L t (z t)) t)
    {s : ℝ} (hs : z s ∈ G) (t : ℝ) : z t ∈ G := by
  letI : IsClosed (G : Set V) := hG
  let q : V →L[ℝ] V ⧸ G := G.mkQ.mkContinuous 1 fun v => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le G v
  let F (r : ℝ) := G.mapQ G (L r).toLinearMap (fun {v} hv => hinv r v hv)
  let a := min s t - 1
  let b := max s t + 1
  have hs' : s ∈ Ioo a b :=
    ⟨(sub_one_lt _).trans_le (min_le_left _ _), (le_max_left _ _).trans_lt (lt_add_one _)⟩
  have ht' : t ∈ Ioo a b :=
    ⟨(sub_one_lt _).trans_le (min_le_right _ _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := L) (s := Icc a b) hL.continuousOn
  let K : ℝ≥0 := ⟨|M| + 1, by positivity⟩
  have hK : 0 < (K : ℝ) := add_pos_of_nonneg_of_pos (abs_nonneg M) zero_lt_one
  have hMK : M ≤ (K : ℝ) := (le_abs_self M).trans (lt_add_one _).le
  have lip (r : ℝ) (hr : r ∈ Ioo a b) : LipschitzOnWith K (F r) univ :=
    (quotient_lipschitz G (L r) _ hK ((hM r (Ioo_subset_Icc_self hr)).trans hMK)).lipschitzOnWith
  have hd (r : ℝ) : HasDerivAt (q ∘ z) (F r (q (z r))) r :=
    q.hasFDerivAt.comp_hasDerivAt r (hz r)
  have h0 (r : ℝ) : HasDerivAt (fun _ : ℝ => (0 : V ⧸ G)) (F r 0) r := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have hq : q (z s) = 0 := (Submodule.Quotient.mk_eq_zero G).mpr hs
  exact (Submodule.Quotient.mk_eq_zero G).mp (ODE_solution_unique_of_mem_Ioo
    (v := fun r => ⇑(F r)) (s := fun _ => univ) (f := q ∘ z) (g := fun _ => 0)
    lip hs' (fun r _ => ⟨hd r, mem_univ _⟩) (fun r _ => ⟨h0 r, mem_univ _⟩) hq ht')

#print axioms mem_of_invariant_ode

end ADM.Quantum.Sharp
