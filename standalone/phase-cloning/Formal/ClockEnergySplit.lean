import Formal.ClockPathEnergy
import Formal.ClockTokenLaw

/-!
Separate energies of clock changes with fixed particle, particle
motion at the blank word, and local defects. Extra particle moves on
illegal words have nonnegative cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] [Fintype B] (f : Policy G B) (u : State G B → ℂ)

def arm (t : V) (x y : Word G B) := Link f (t,x) (t,y)

def within (t : V) := (∑ x, ∑ y, Laplacian.edge (arm f t) (fun x => u (t,x)) x y) / 2

def top (u : State G B → ℂ) (t : V) := u (t,blank G B)

def motion (u : State G B → ℂ) :=
  (∑ t, ∑ j, Laplacian.edge G.Adj (top u) t j) / 2

def errors := ∑ a, penalty f a * Complex.normSq (u a)

theorem within_nn (t : V) : 0 ≤ within f u t :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Laplacian.edge_nn ..) (by norm_num)

omit [Fintype B] [DecidableEq V] in
theorem motion_nn : 0 ≤ motion u :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Laplacian.edge_nn ..) (by norm_num)

theorem errors_nn : 0 ≤ errors f u :=
  sum_nonneg fun _ _ => mul_nonneg (penalty_nn ..) (Complex.normSq_nonneg _)

omit [Fintype B] in
theorem penalty_one (a : State G B) (e : ¬Valid f a.1 a.2) : 1 ≤ penalty f a := by
  rw [← passes] at e
  obtain ⟨i,h⟩ := not_forall.mp e
  have z (j) (_ : j ∈ univ) : (0:ℝ) ≤ if Pass f a j then 0 else 1 := by split <;> norm_num
  exact (if_neg h).symm.le.trans (single_le_sum z (mem_univ i))

omit [Fintype B] [Fintype V] in
theorem link_blank (i j : V) (ne : i ≠ j) :
    Link f (i,blank G B) (j,blank G B) ↔ G.Adj i j := by
  constructor
  · rintro (⟨k,_⟩|⟨_,g,_⟩)
    · exact (ne k).elim
    exact g
  intro g; exact Or.inr ⟨rfl,g,rfl,rfl⟩

theorem split_lower : errors f u + (∑ t, within f u t) + motion u ≤ energy f u := by
  let e := Laplacian.edge (Link f) u
  let m := Laplacian.edge G.Adj (top u)
  have h (i j : V) :
      (if j = i then (2:ℝ)*within f u i else 0) + m i j ≤
        ∑ x, ∑ y, e (i,x) (j,y) := by
    by_cases k : j = i
    · subst j
      have z : m i i = 0 := by simp [m,Laplacian.edge]
      rw [if_pos rfl,z,add_zero,within,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact le_rfl
    rw [if_neg k,zero_add]
    have b : m i j = e (i,blank G B) (j,blank G B) := by
      simp only [m,e,Laplacian.edge,top,link_blank f i j (Ne.symm k)]
    rw [b]
    refine le_trans ?_ (single_le_sum (f := fun x => ∑ y, e (i,x) (j,y))
      (fun _ _ => sum_nonneg fun _ _ => Laplacian.edge_nn ..) (mem_univ (blank G B)))
    exact single_le_sum (f := fun y => e (i,blank G B) (j,y))
      (fun _ _ => Laplacian.edge_nn ..) (mem_univ (blank G B))
  have z := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum] at z
  unfold energy Laplacian.energy
  change errors f u + _ + (∑ i, ∑ j, m i j) / 2 ≤ errors f u + (∑ a, ∑ b, e a b) / 2
  simp only [Fintype.sum_prod_type]
  conv_rhs => rhs; lhs; arg 2; ext i; rw [sum_comm]
  linarith

omit [Fintype B] in
theorem activation_path (track : Track G) {t : V} {x : Word G B} (v : Valid f t x) :
    Laplacian.Path (arm f t) (fun y => (active y).card) (blank G B) x := by
  have p := v.built track
  induction p with
  | start => exact .start
  | @add z i _ _ b ih =>
    have m : Move f i z (write f z i) := ⟨b,rfl⟩
    have e : Link f (t,write f z i) (t,z) :=
      Or.inl ⟨rfl,i,Or.inr ⟨m,v.count _ m.on⟩⟩
    exact .step (ih (v.down m)) e m.size

theorem deviation (track : Track G) (a : State G B) (v : Valid f a.1 a.2) :
    Complex.normSq (u a - top u a.1) ≤ (Fintype.card V:ℝ) * within f u a.1 := by
  have h := Laplacian.path_bound (arm f a.1) _ (fun x => u (a.1,x))
    (fun _ _ => Link.symm) (activation_path f track v)
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (within_nn ..))

end ClockNetwork.Token
