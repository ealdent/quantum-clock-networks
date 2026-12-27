import Formal.ClockRankCostDiagonal

/-!
The part of energy left out by rational projection is constant
on each transition of the test. Hence it commutes with the test,
even if different original energies have the same projected value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage Selection
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
variable {H P : Operator X} {E : I → ℝ} (B : Bands H E) (s : SymmetricOp H)

omit [DecidableEq I] in
theorem across {F : Operator X} (q : SymmetricOp F) (f : ℝ → ℝ)
    (d : ∀ i u, F (B.part i u) = (f (E i):ℂ) • B.part i u)
    (e : ∀ L : Link H P, f L.x = f L.y) : Commute F P := by
  apply LinearMap.ext
  intro v
  apply Apparatus.equal
  intro u
  change (dot u (F (P v))).re = (dot u (P (F v))).re
  rw [q,← B.total u,← B.total v]
  congr 1
  simp only [map_sum,dot_sum_left,dot_sum_r,d,map_smul,dot_scale_l,dot_scale_r,
    Complex.conj_ofReal,mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases z : dot (B.part i u) (P (B.part j v)) = 0
  · simp [z]
  have g : f (E i) = f (E j) := e ⟨_,_,_,_,B.value i u,B.value j v,z⟩
  rw [g]

include s
omit [DecidableEq I] in
theorem stays (f : ℝ → ℝ) : Commute H (diagonal B f) :=
  Commute.sum_right _ _ _ fun i _ => ((B.commute H s (Commute.refl _) i).symm.smul_right _)

omit [DecidableEq I] in
theorem remainder_sym (f : ℝ → ℝ) : SymmetricOp (H-diagonal B f) := by
  intro u v
  rw [LinearMap.sub_apply,LinearMap.sub_apply,dot_sub_r,dot_sub_l,s,herm B f]

theorem remainder {π : ℝ →ₗ[ℚ] ℝ} (p : ∀ L : Link H P, π L.gap = L.gap) :
    Commute (H-diagonal B π) P := by
  refine across B (remainder_sym B s π) (fun x => x-π x) ?_ ?_
  · intro i u
    rw [LinearMap.sub_apply,B.value,at_band B s,Complex.ofReal_sub,sub_smul]
  intro L
  have g := p L
  rw [Link.gap,map_sub] at g
  linarith

end ClockNetwork.RankCost
