import Formal.ClockInterveneFrontierGain

/-! A single stationary explanation for all internal experiments exists precisely when no nonzero clock energy difference is shared with a meter difference. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {h : A → ℝ} {k : B → ℝ}

def explains (h : A → ℝ) (k : B → ℝ) :=
  ∃ R, allowed h k R ∧ ∀ v, process (first (sumLaw h k)) v → v (signal (A × B)) = v R

theorem no_difference (e : Function.Injective (sumLaw h k)) : explains h k := by
  obtain ⟨a,b,c⟩ := Menu.admitted (grid h k) (valid (X := A)) (valid (X := B))
  refine ⟨_,⟨a,b,c⟩,?_⟩
  intro v z
  obtain ⟨_,_,_,w⟩ := z
  exact ((w _).symm.trans (congrArg v (no_match e)))

theorem decision (p : Function.Injective h) (q : Function.Injective k) :
    ¬explains h k ↔ ∃ i j u v, h i - h j ≠ 0 ∧ h i - h j = k u - k v := by
  rw [← gap_match h k p q]
  refine ⟨fun a b => a (no_difference b),?_⟩
  intro n e
  obtain ⟨R,a,z⟩ := e
  let G := sumLaw h k
  have b : (0:ℝ) ≤ 1/2 := by norm_num
  have u := z (fun T => (weight T (test G (1/2))).re)
    ⟨_,physical_test _ _ b,fun _ => rfl,fun _ => congrArg Complex.re
      (invariant_read (conserving G (1/2)) _)⟩
  have ge := (gain G (by norm_num : (0:ℝ)<1/2) (by norm_num)).mpr n
  exact ge.not_ge ((attains G _).symm.le.trans (u.le.trans (guarantee p q b R a)))

theorem exact_size (p : Function.Injective h) (q : Function.Injective k) {α : ℝ}
    (n : 0 ≤ α) (e : α ≤ 1) :
    controls h k α (test (sumLaw h k) α) ∧
      ∃ R, allowed h k R ∧ (weight R (test (sumLaw h k) α)).re = α := by
  refine ⟨guarantee p q n,?_⟩
  obtain ⟨i,_,a⟩ := exists_min_image (univ : Finset A) h univ_nonempty
  obtain ⟨j,_,b⟩ := exists_min_image (univ : Finset B) k univ_nonempty
  let G := sumLaw h k
  let x := (i,j)
  have d : count G (G x) = 1 := by
    have t : band G (G x) = {x} := by
      ext ⟨v,w⟩
      rw [mem,mem_singleton]
      refine ⟨?_,fun u => congrArg G u⟩
      change h v + k w = h i + k j → _
      intro z
      have u := a v (mem_univ _)
      have y := b w (mem_univ _)
      exact Prod.ext (p (by linarith)) (q (by linarith))
    simp [count,t]
  refine ⟨_,point h k (x,x),?_⟩
  have c := (mem G (G x) x).mpr rfl
  have m := aligned G α c c
  rw [credit,d,one_mul,min_eq_right e,div_one] at m
  simpa [weight,diagAt,ite_and] using m
end Frontier

end ClockNetwork.Intervene.Visibility
