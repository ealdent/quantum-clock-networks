import SplitTaubWaveBase

/-! # Pure-wave obstruction and distinct nonlinear tangent tests on the same grid -/
noncomputable section
namespace ADM.Split.TaubWave
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq)
open TraceWave
open Laplace (normalEdge)
variable {n : ℕ} {k : ℤ} {y : ℝ → Raw n}

variable {P : Tensor ℝ} {δ ε a b τ : ℝ}

theorem trace_required (hk : Nonalias n k) (hP : Sym P)
    (hw : a ≠ 0 ∨ b ≠ 0)
    (h : Allows (normal 1) (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P) ∨
      Allows (normalEdge 1) (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P)) :
    diag P ≠ 0 := by
  rcases h with h | h
  · exact old_needs_trace hk δ ε a b hw hP (old_zero h)
  exact edge_needs_trace hk δ ε a b hw hP (edge_zero h)

theorem no_pure (hk : Nonalias n k) (hw : a ≠ 0 ∨ b ≠ 0) (δ ε : ℝ) :
    let v := Dispersion.direction (a • cosMode n k δ) (b • cosMode n k ε)
    ¬ Allows (normal 1) v ∧ ¬ Allows (normalEdge 1) v := by
  dsimp only
  rw [← direction_zero]
  have hz : diag ((0:ℝ) • (delta : Tensor ℝ)) = 0 := by simp [diag]
  have hs : Sym ((0:ℝ) • (delta : Tensor ℝ)) := by simp [Sym]
  exact ⟨fun h => trace_required (δ:=δ) (ε:=ε) hk hs hw (Or.inl h) hz,
    fun h => trace_required (δ:=δ) (ε:=ε) hk hs hw (Or.inr h) hz⟩

theorem strict (hk : Nonalias n k) : oldSq (mesh n) k < newSq (mesh n) k := by
  have hh := mesh_pos n
  have h := (Dispersion.nonalias_iff _ _).mp hk
  have ht : Real.sin (k * mesh n / 2) ≠ 0 := by
    intro he
    apply h
    rw [show (k:ℝ) * mesh n = 2 * (k * mesh n / 2) by ring, Real.sin_two_mul,he,mul_zero,zero_mul]
  rw [← sub_pos, Dispersion.difference]
  positivity

/-- Even with the same homogeneous tensor momentum, a nonvanishing metric mode
cannot be an admissible tangent for both rules at that resolution. -/
theorem disjoint (hk : Nonalias n k) (hP : Sym P)
    (ho : Allows (normal 1) (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P))
    (he : Allows (normalEdge 1) (withMomentum (a • cosMode n k δ) (b • cosMode n k ε) P)) :
    a = 0 := by
  have h₀ := old_zero ho
  have h₁ := edge_zero he
  rw [old_tensor hk δ ε a b hP] at h₀
  rw [edge_tensor hk δ ε a b hP] at h₁
  by_contra ha
  linarith only [h₀,h₁,mul_lt_mul_of_pos_right (strict hk) (sq_pos_of_ne_zero ha)]

#print axioms trace_required
#print axioms no_pure
#print axioms strict
#print axioms disjoint

end ADM.Split.TaubWave
