import JointKernel

/-!
# Exact order of the iterates of a single unit test

An inserted local potential can raise polynomial order by one. The
mixed kinetic term lowers it. Frozen derivatives are taken only in
the scalar arguments of a polynomial. No ordinary higher variation
of a single local atom occurs in the formula below.
-/
noncomputable section
namespace Wheeler.Calculus
open Poly Domain
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable {C : Calculus Q L V P}

private theorem frozen_mul_zero (q : Q) (u : L) (F : Poly L) (xs : List V)
    (h : ∀ ys : List V, xs.length ≤ ys.length + 1 → C.val q (C.frozen q ys F) = 0) :
    C.val q (C.frozen q xs (mul (atom u) F)) = 0 := by
  induction xs using List.reverseRecOn generalizing F with
  | nil =>
    change C.value q u * C.val q (C.frozen q [] F) = 0
    rw [h [] (by simp), mul_zero]
  | append_singleton xs w ih =>
    simp only [List.length_append, List.length_singleton] at h
    rw [frozen_append, frozen_cons, frozen_nil, freeze_mul, freeze_atom, frozen_add]
    have e : C.val q (C.frozen q xs (mul (lit (C.dirAt q w u)) F)) =
        C.dirAt q w u * C.val q (C.frozen q xs F) := iter_scale _ _ _ _
    have g : C.val q (C.frozen q xs (mul (atom u) (freeze (C.dirAt q w) F))) = 0 := by
      apply ih
      intro ys hy
      have a := h (ys ++ [w]) (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [frozen_append, frozen_cons, frozen_nil] at a
    exact (congrArg₂ (· + ·) (e.trans (mul_eq_zero_of_right _ (h xs le_rfl))) g).trans
      (add_zero _)

theorem Below.atom_mul {k : ℕ} {F : Poly L} (h : C.Below k F) (d : C.Locality) (u : L) :
    C.Below (k+1) (mul (atom u) F) := by
  intro q xs hx
  exact frozen_mul_zero q u F xs fun ys hy => h.mono d (show k ≤ ys.length by omega) q ys rfl

namespace Normal

def unitIter (n : C.Normal) : ℕ → Poly L
  | 0 => lit 1
  | j + 1 => Poly.H n.N n.U (unitIter n j)

variable (n : C.Normal) (d : C.Locality) (hd : n.Differential)
include d hd

theorem unitIter_below (j : ℕ) : C.Below (j+1) (n.unitIter j) := by
  induction j with
  | zero =>
    intro q xs hx
    exact frozenOrder_zero (lit 1) (xs.map (C.dirAt q)) (C.value q)
      (by rw [List.length_map, hx]; exact le_rfl)
  | succ j ih =>
    have hk : C.Below j (kin n.N (n.unitIter j)) := d.zero_kinetic ih hd
    exact ((hk.mono d (show j ≤ j+2 by omega)).scale (-1)).add (ih.atom_mul d n.U)

theorem unitIter_top (q : Q) (w : V) (j : ℕ) :
    C.val q (C.frozen q (List.replicate j w) (n.unitIter j)) =
      (j.factorial : ℝ) * C.dirAt q w n.U ^ j := by
  induction j with
  | zero => simp [unitIter, val]
  | succ j ih =>
    have hf := n.unitIter_below d hd j
    have hk : C.Below (j+1) (mul (lit (-1)) (kin n.N (n.unitIter j))) :=
      (Below.mono (d.zero_kinetic hf hd) d (Nat.le_succ j)).scale _
    rw [unitIter, Poly.H, C.frozen_add]
    change C.val q (C.frozen q _ (mul (lit (-1)) (kin n.N (n.unitIter j)))) +
      C.val q (C.frozen q _ (mul (atom n.U) (n.unitIter j))) = _
    rw [hk _ _ (List.length_replicate ..), frozen_atom_repeat, hf _ _ (List.length_replicate ..),
      ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

#print axioms unitIter_below
#print axioms unitIter_top
end Normal

theorem independent_layers {E : Type} [AddCommGroup E] [Module ℂ E]
    (layers : ℕ → Submodule ℂ E) (mono : Monotone layers) (f : ℕ → E)
    (up : ∀ j, f j ∈ layers (j+1)) (down : ∀ j, f j ∉ layers j) :
    LinearIndependent ℂ f := by
  classical
  rw [linearIndependent_iff']
  intro s a hs i hi
  by_contra hn
  let t := s.filter fun k => a k ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let k := t.max' ht
  have hk : k ∈ t := t.max'_mem ht
  have e : ∑ j ∈ t, a j • f j = 0 := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hs
    intro j _ hne he
    exact hne (by rw [he, zero_smul])
  rw [← Finset.add_sum_erase _ _ hk, add_eq_zero_iff_eq_neg] at e
  apply down k
  rw [← (layers k).smul_mem_iff (Finset.mem_filter.mp hk).2, e]
  apply (layers k).neg_mem
  apply (layers k).sum_mem
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  have hlt : j < k := lt_of_le_of_ne (t.le_max' j hj) hne
  exact (layers k).smul_mem _ (mono hlt (up j))

#print axioms Below.atom_mul
#print axioms independent_layers
end Wheeler.Calculus
