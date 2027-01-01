import GowdyCrossRankJet
import GowdyCrossRankShape

/-! # Mixed curvature forbids a common diagonal orbit basis

Nonzero mixed curvature at a single positive time point rules out even a
first-order diagonal frame there, hence every fixed real change of basis
on a neighborhood or on the full positive-time domain. The exact condition
for a common frame on a region is given separately by diagonalOn_iff. -/

noncomputable section
namespace ADM.Gowdy.Cross
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {φ ψ γ : Field} {p : ℝ × ℝ} {a b c d : ℝ}

theorem DiagonalOn.mono {l k : Filter (ℝ × ℝ)} (h : DiagonalOn φ ψ l) (hle : k ≤ l) :
    DiagonalOn φ ψ k := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  exact ⟨a,b,c,d,hd,he.filter_mono hle⟩

theorem DiagonalOn.jet (h : DiagonalOn φ ψ (𝓝 p)) : DiagonalJet φ ψ p := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  exact diagonalJet_of_local_diagonal hd he

variable (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hp

theorem no_local_diagonal_of_jac (h : jac φ ψ p ≠ dx ψ p / p.1) :
    ¬DiagonalOn φ ψ (𝓝 p) := fun hd => h (jac_of_diagonalJet hφ hψ p hp hd.jet)

include hγ

theorem mixed_curvature_ne_iff_not_diagonalJet :
    Riem φ ψ γ 0 1 2 3 p ≠ 0 ↔ ¬DiagonalJet φ ψ p := by
  rw [mixed_curvature_ne_iff hφ hψ hγ p hp,diagonalJet_iff hφ hψ p hp]

theorem no_local_diagonal_of_mixed (h : Riem φ ψ γ 0 1 2 3 p ≠ 0) :
    ¬DiagonalOn φ ψ (𝓝 p) :=
  fun hd => (mixed_curvature_ne_iff_not_diagonalJet hφ hψ hγ p hp).mp h hd.jet

theorem no_diagonal_of_mixed (h : Riem φ ψ γ 0 1 2 3 p ≠ 0) :
    ¬∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ ∀ q : ℝ × ℝ, 0 < q.1 →
      a*c*q.1^2*Real.exp (-φ q) + Real.exp (φ q)*(b+a*ψ q)*(d+c*ψ q) = 0 := by
  rintro ⟨a,b,c,d,hdet,hd⟩
  apply (mixed_curvature_ne_iff hφ hψ hγ p hp).mp h
  apply jac_of_diagonal hφ hψ p hp hdet
  intro q hq
  rw [orbitCross_eq]
  exact hd q hq

#print axioms DiagonalOn.mono
#print axioms DiagonalOn.jet
#print axioms no_local_diagonal_of_jac
#print axioms mixed_curvature_ne_iff_not_diagonalJet
#print axioms no_local_diagonal_of_mixed
#print axioms no_diagonal_of_mixed

end ADM.Gowdy.Cross
