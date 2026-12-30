import ModularTime.FourMass

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

variable {u q : I → ℝ}

omit [DecidableEq I] in
theorem support_size (t : P.twin) (a : ∀ i, 0 ≤ u i) (b : ∀ i, u i ≤ 2*P.T)
    (n : ∑ i, q i = 1) (f : null u q)
    (h : ∀ i, q i ≠ 0 → P.slack (u i) = 0)
    (v : ∑ i, q i * u i ^ 2 = P.T * mean u q) : 4 ≤ Fintype.card I := by
  let p := P.masses u q
  have g := P.preserve a b h
  have m : ∑ i, p i = 1 := by simpa [p,n] using g (fun _ => 1)
  have j : ∑ i, p i * P.line i ^ 2 = P.T * mean P.line p := by
    rw [mean,show p = P.masses u q from rfl,g (fun x => x^2),g (fun x => x)]
    exact v
  have r : null P.line p := by
    obtain ⟨c,s⟩ := null_phase f
    apply null_of_rotated 0
    · simpa [p,c] using g cos
    simp only [zero_sub,sin_neg,mul_neg,sum_neg_distrib]
    rw [show p = P.masses u q from rfl,g sin,s,neg_zero]
  have yn (i) := P.no_loss t r m j i
  have d (i) : ∃ k, u k = P.line i := by
    by_contra! e
    apply yn i
    exact sum_eq_zero fun k _ => if_neg (e k)
  choose α w using d
  have e : Function.Injective α := by
    intro i j z
    exact P.unique ((w i).symm.trans ((congrArg u z).trans (w j)))
  simpa using Fintype.card_le_of_injective α e

omit [DecidableEq I] in
theorem gap_at_three (t : P.twin) (a : ∀ i, 0 ≤ u i) (b : ∀ i, u i ≤ 2*P.T)
    (l : ∀ i, 0 ≤ q i) (n : ∑ i, q i = 1) (f : null u q)
    (S : 0 < ∑ i, q i * u i ^ 2) (m : Fintype.card I < 4) :
    variance u q / (∑ i, q i*u i^2) < P.threshold := by
  let y := ∑ i, q i*u i^2
  have w (i) (_ : i ∈ univ) : 0 ≤ q i * P.slack (u i) :=
    mul_nonneg (l i) (P.nonnegative (a i) (b i))
  have d : 0 < (P.T * mean u q-y)^2 + y * (∑ i, q i*P.slack (u i)) := by
    by_contra! v
    have h : (P.T * mean u q-y)^2 = 0 :=
      le_antisymm (by linarith [mul_nonneg (show 0 ≤ y from S.le) (sum_nonneg w)]) (sq_nonneg _)
    have g : ∑ i, q i*P.slack (u i) = 0 := by
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (show 0 < y from S)) (sum_nonneg w)
    exact m.not_ge (P.support_size t a b n f
      (fun i z => (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg w).mp g i (mem_univ _))).resolve_left z)
      (sub_eq_zero.mp (sq_eq_zero_iff.mp h)).symm)
  rw [P.cost n f] at d
  unfold y at d
  rw [variance,threshold,div_lt_div_iff₀ S (sq_pos_of_pos P.Tpos)]
  linarith

end Arc

end Bandwidth

end ModularTime.Krylov
end
