import SliceTilePart

/-! # Interpolation reproduces the assigned commutator weight -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
variable (f : Factors G H) (P : Packets H K)

theorem share_live (h : share n p r t ≠ 0) : live n p r ∧ live n p t := by
  have hd : detail p.1 p.2 ≠ 0 := fun he => h (by simp [share,he])
  constructor
  · refine ⟨hd,?_⟩
    by_contra! he
    exact h (by simp [share,he])
  · refine ⟨hd,?_⟩
    by_contra! he
    exact h (by simp [share,he])

theorem part_skew (n : ℕ) (p : ℤ × ℤ) (r t : ℝ) (v w : E) :
    ⟪part f n p r v,part f n p t w⟫_ℂ - ⟪part f n p t v,part f n p r w⟫_ℂ =
      (share n p r t : ℂ)*⟪v,(G r*G t-G t*G r) w⟫_ℂ := by
  by_cases h : live n p r ∧ live n p t
  · rw [part_eq f h.1,part_eq f h.2,
      combine_skew f (size_pos _) (a:=origin n p) h.1.time h.2.time]
    unfold first second share
    push_cast
    ring
  have hz : share n p r t = 0 := by
    by_contra he
    exact h (share_live he)
  rcases not_and_or.mp h with hh|hh <;> simp [part_zero f hh,hz]
#print axioms share_live
#print axioms part_skew

end Mesh

end ADM.Slice
