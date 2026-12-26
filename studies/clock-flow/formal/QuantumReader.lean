import ClockFlow.BoostFidelity

/-! Bound on arbitrary recovery from one room. Use wedge algebras
enlarged at finitely many interior points with independent ancillary
matrices for the unitary dilations of the decoders. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]
open Real Set Wedge
variable {a b c d m r s t R T w F : ℝ} {k : ℕ}
  {M : ℝ → ℝ → Set (End ℝ E)} {X : Block D E} {W : Fin k → Block D E}
  {v : Fin k → E} {x : E}

structure Readers (M : ℝ → ℝ → Set (End ℝ E)) (X : Block D E)
    (W : Fin k → Block D E) (v : Fin k → E) (x : E)
    (a b c d r F : ℝ) : Prop where
  order : Wedge.Order M
  sides : 0<a ∧ 0<b ∧ 0<c ∧ 0<d
  width : span a b c d ≤ r
  pos : 0 ≤ r
  support : ∀ i p q, (W i).u p q ∈ receive M a b c d (rapidity r i)
  reference : ∀ i, Apart X (W i)
  norm : ‖x‖=1
  move : ∀ i, ‖v i‖=1
  success : ∀ i, ‖test X (W i) (v i)‖^2=F

namespace Readers
variable (p : Readers M X W v x a b c d r F)
include p

theorem later {i j : Fin k} (e : i < j) : Apart (W i) (W j) := by
  obtain ⟨l,u,z,f⟩ := p.sides
  have s := spaced p.order l u z f p.pos p.width e
  intro α β γ τ
  exact mem_centralizer_iff.mp (s (p.support i α β)) _ (p.support j γ τ)

theorem all (i j : Fin k) (e : i ≠ j) : Apart (W i) (W j) := by
  rcases lt_or_gt_of_ne e with h|h
  · exact p.later h
  exact (p.later h).rev

theorem fraction [Nonempty D] {ε : ℝ} (h : 0<k) (c : ∀ i, ‖v i-x‖ ≤ ε) :
    F ≤ (Fintype.card D:ℝ)⁻¹+(1-(Fintype.card D:ℝ)⁻¹)/k+ε :=
  fixed W p.reference p.all p.norm _ p.move p.success c h

theorem bound [Nonempty D] (h : 0<k) (z : 0 ≤ m)
    (f : ∀ i, ‖v i-x‖^2 ≤ 2*|rapidity r i| *m) :
    F ≤ (Fintype.card D:ℝ)⁻¹+(1-(Fintype.card D:ℝ)⁻¹)/k+√(((k:ℝ)-1)*r*m) := by
  apply p.fraction h
  intro i
  exact Real.le_sqrt_of_sq_le ((f i).trans (mul_le_mul_of_nonneg_right (reach p.pos i) z))

end Readers
end ClockFlow.Broadcast
