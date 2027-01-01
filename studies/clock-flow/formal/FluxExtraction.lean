import ClockFlow.FluxRephase
import ClockFlow.FluxBalance

/-! All admissible two-record states face the same row bounds,
including those with coherences between unrelated energy pairs. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset PhaseOrbit Cube
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
  {W : Double I} {A : Edge I} {B C : Obs I}

omit [Fintype I] in
theorem discard (h : Balanced W) (B C : Obs I) (u v : I × I)
    (n : v ≠ u.swap) (l : List (I × Bool)) (all : ∀ i, i ∈ l) (x : Signs I) :
    smooth l (term W B C u v) x = 0 := by
  by_cases t : Static.Aligned v.1 u.1 u.2 v.2
  · rcases t with ⟨a,b⟩|⟨a,b⟩
    · have e : v=u := Prod.ext a b.symm
      subst v
      have f : term W B C u u = fun _ => 0 := by
        funext y
        simp only [term,diff,h u,sub_self,zero_mul,Complex.zero_re]
      rw [f,smooth_const]
    exact False.elim (n (Prod.ext a b.symm))
  obtain ⟨i,hg⟩ := changed _ _ _ _ t
  have z (y : Signs I) : term W B C u v (Cube.flip i y) = -term W B C u v y := by
    simp only [term,hg,mul_neg,Complex.neg_re]
  rw [kill l (all i) _ z]

theorem isolate (h : Balanced W) (B C : Obs I)
    (l : List (I × Bool)) (all : ∀ i, i ∈ l) (x : Signs I) :
    smooth l (fun y => imbalance W (phased y B) (phased y C)) x =
    ∑ u : I × I, (diff W u u.swap * (B u.2 u.1 * C u.1 u.2)).re := by
  simp only [term_sum]
  rw [smooth_sum _ (fun u y => ∑ v, term W B C u v y)]
  apply sum_congr rfl
  intro u _
  rw [smooth_sum _ (term W B C u),sum_eq_single u.swap]
  · have a : Static.Aligned u.swap.1 u.1 u.2 u.swap.2 := Or.inr ⟨rfl,rfl⟩
    have e : term W B C u u.swap = fun _ =>
        (diff W u u.swap * (B u.2 u.1 * C u.1 u.2)).re := by
      funext y
      rw [term,retained _ _ _ a,mul_one]
      rfl
    rw [e,smooth_const]
  · exact fun v _ n => discard h B C u v n l all x
  simp

theorem extract (h : W.IsHermitian) (f : Fits W A) (k : Pair B C) :
    flux (exchange W) B C = flux A B C := by
  let l := (univ : Finset (I × Bool)).toList
  have all (i : I × Bool) : i ∈ l := by simp [l]
  have g := isolate (symmetry h f) B C l all (fun _ => false)
  rw [swap_sum h k.1.herm k.2.1.herm] at g
  have t : (fun y => imbalance W (phased y B) (phased y C)) = fun _ => flux A B C := by
    funext y
    rw [f _ _ (phased_pair y k),phased_flux]
  rw [t,smooth_const] at g
  exact g.symm

theorem gap [Nonempty I] (h : W.IsHermitian) (f : Fits W A) (s : Skew A) :
    ∃ g : I → ℝ, ∀ i j, exchange W i j = A i j + (g i - g j) := by
  let G : Edge I := fun i j => exchange W i j - A i j
  have sk : Skew G := by
    intro i j
    simp only [G,exchange_skew h i j,s i j]
    ring
  have z : Flat G := by
    apply (current_zero sk).mp
    intro M N u
    have r := extract h f u
    unfold flux at *
    simp only [G,sub_mul,sum_sub_distrib,r,sub_self]
  obtain ⟨g,w⟩ := (primitive sk).mp z
  refine ⟨g,fun i j => ?_⟩
  have t := congrFun (congrFun w i) j
  change exchange W i j - A i j = g i - g j at t
  linarith

end ClockFlow.Flux.Record
