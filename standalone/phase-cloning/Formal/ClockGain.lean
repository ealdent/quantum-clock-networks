import Formal.ClockHamiltonian

/-!
A local, graph-size independent energy separation. If one more site
can flip, place a second copy of the old optimal vector on words with
that site written last. At most its neighbouring terms can be lost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

section Algebra
omit [DecidableEq V] in
section

def gain (d : ℕ) : ℝ := (Real.sqrt ((d : ℝ)^2 + 4) - d) / 2

theorem gain_pos (d : ℕ) : 0 < gain d := by
  have a : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have h := Real.sq_sqrt (show 0 ≤ (d : ℝ)^2 + 4 by positivity)
  have n := Real.sqrt_nonneg ((d : ℝ)^2 + 4)
  unfold gain; nlinarith

theorem gain_eq (d : ℕ) : (gain d)^2 + d * gain d = 1 := by
  have h := Real.sq_sqrt (show 0 ≤ (d : ℝ)^2 + 4 by positivity)
  unfold gain; linarith

theorem gain_ge {d t : ℕ} (le : d ≤ t) : 1 / ((t : ℝ)+1) ≤ gain d := by
  have nd : 0 ≤ (d : ℝ) := by positivity
  have eq := gain_eq d
  have pos := gain_pos d
  have lt : (gain d)^2 ≤ 1 := by linarith [mul_nonneg nd pos.le]
  have ub : gain d ≤ 1 := by nlinarith
  have r : (d : ℝ) ≤ t := by exact_mod_cast le
  apply (div_le_iff₀ (by positivity : 0 < (t : ℝ)+1)).mpr
  nlinarith

theorem gain_step {a b : ℝ} {d : ℕ}
    (h : (1+gain d ^ 2)*a+2*gain d-(d : ℝ)*gain d ^ 2 ≤ (1+gain d ^ 2)*b) :
    a + gain d ≤ b := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + gain d ^ 2 by positivity)
  linarith [congrArg (fun x => gain d * x) (gain_eq d)]

end
end Algebra

variable {D : Finset V} {i j : V}

def low (G : SimpleGraph V) (D : Finset V) (j : V) : Diagram G D ↪ Diagram G (insert j D) where
  toFun x := ⟨x.val,x.property.mono (subset_insert _ _)⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun t : Diagram G (insert j D) => t.val) e)

theorem available (x : Diagram G D) (out : j ∉ D) : ready x.val j :=
  x.property.ready_iff.mpr (x.property.outside out)

def high (G : SimpleGraph V) (D : Finset V) (j : V) (out : j ∉ D) :
    Diagram G D ↪ Diagram G (insert j D) where
  toFun x := ⟨_,(low G D j x).property.add (mem_insert_self j D) (available x out)⟩
  inj' := by
    intro x y e
    have h : write (fixed G) x.val j = write (fixed G) y.val j := congrArg Subtype.val e
    have b := congrArg (fun t => clear t j) h
    apply Subtype.ext
    exact (clear_write _ (available x out).1).symm.trans
      (b.trans (clear_write _ (available y out).1))

theorem separate (out : j ∉ D) (x y : Diagram G D) :
    low G D j x ≠ high G D j out y := by
  intro e
  have h : x.val = write (fixed G) y.val j := congrArg Subtype.val e
  exact written (fixed G) y.val j (by rw [← h]; exact (available x out).1)

theorem twin (out : j ∉ D) (x : Diagram G D) :
    1 ≤ (core G (insert j D)).val (low G D j x) (high G D j out x) :=
  (hop_one (f := fixed G) (D := insert j D) (w := Subtype.val) (a := low G D j x)
    (b := high G D j out x) ⟨j,mem_insert_self _ _,Or.inl ⟨available x out,rfl⟩⟩).ge

theorem low_keep (G : SimpleGraph V) (D : Finset V) (j : V) (x y : Diagram G D) :
    (core G D).val x y ≤ (core G (insert j D)).val (low G D j x) (low G D j y) := by
  apply hop_le
  rintro ⟨i,k,h⟩
  exact ⟨i,mem_insert_of_mem k,h⟩

theorem lift_move (out : j ∉ D) (x y : Diagram G D) (hi : i ∈ D) (far : ¬G.Adj j i)
    (m : Move (fixed G) i x.val y.val) :
    Move (fixed G) i (high G D j out x).val (high G D j out y).val := by
  have e : i ≠ j := by rintro rfl; contradiction
  refine ⟨(ready_write (fixed G) (available x out) _).mpr ⟨e,m.1⟩,?_⟩
  exact (commute (fixed G) x.val e.symm far).trans (congrArg (fun t => write (fixed G) t j) m.2)

variable [Fintype V]

omit [DecidableEq V] in
def hood (G : SimpleGraph V) (i : V) : Finset V := univ.filter (G.Adj i)

theorem high_keep (out : j ∉ D) (x y : Diagram G D) :
    (core G D).val x y ≤ (core G (insert j D)).val (high G D j out x) (high G D j out y) +
      (hops (fixed G) (hood G j) (fun u : Diagram G D => u.val)).val x y := by
  by_cases h : Neighbours (fixed G) D x.val y.val
  · change (hops _ D Subtype.val).val x y ≤ _
    rw [hop_one h]
    obtain ⟨i,hi,a⟩ := h
    by_cases near : G.Adj j i
    · rw [hop_one (w := fun u : Diagram G D => u.val) ⟨i,by simp [hood,near],a⟩]
      exact le_add_of_nonneg_left (Kernel.nn ..)
    have n : Neighbours (fixed G) (insert j D) (high G D j out x).val (high G D j out y).val :=
      ⟨i,mem_insert_of_mem hi,a.imp (lift_move out x y hi near) (lift_move out y x hi near)⟩
    exact le_add_of_le_of_nonneg (hop_one (w := Subtype.val) n).ge (Kernel.nn ..)
  change (hops _ D Subtype.val).val x y ≤ _
  rw [hop_zero h]; exact add_nonneg (Kernel.nn ..) (Kernel.nn ..)

theorem high_loss (out : j ∉ D) (u : Diagram G D → ℝ) (nu : ∀ x, 0 ≤ u x) :
    (core G D).form u - (hood G j).card * mass u ≤
      (core G (insert j D)).form (pad (high G D j out) u) := by
  let L := hops (fixed G) (hood G j) (fun x : Diagram G D => x.val)
  have cap : L.form u ≤ (hood G j).card * mass u :=
    capacity _ _ Subtype.val_injective u
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (add_le_add le_rfl cap)
  unfold Kernel.form
  rw [Kernel.pair_pad]
  simp only [Kernel.pair,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (high_keep out x y) (nu x)) (nu y)

theorem improve (G : SimpleGraph V) (out : j ∉ D) :
    score G D + gain (hood G j).card ≤ score G (insert j D) :=
  gain_step ((core G D).two_copies _ _ _ (separate out) (low_keep G D j) (twin out)
    _ (high_loss out) (gain_pos _).le)

omit [DecidableEq V] in
def price (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ i ∈ S, gain (hood G i).card

omit [DecidableEq V] in
theorem price_lb (G : SimpleGraph V) (S : Finset V) {t : ℕ}
    (ht : ∀ i ∈ S, (hood G i).card ≤ t) :
    (S.card : ℝ) / (t+1) ≤ price G S := by
  have h := sum_le_sum (s := S) fun i hi => gain_ge (ht i hi)
  simpa [price,div_eq_mul_inv] using h

omit [DecidableEq V] in
theorem price_nonneg (G : SimpleGraph V) (S : Finset V) : 0 ≤ price G S :=
  sum_nonneg fun _ _ => (gain_pos _).le

omit [DecidableEq V] in
theorem price_positive (G : SimpleGraph V) {S : Finset V} (h : S.Nonempty) : 0 < price G S :=
  sum_pos (fun _ _ => gain_pos _) h

theorem add_sites (G : SimpleGraph V) {S : Finset V} (sep : Disjoint D S) :
    score G D + price G S ≤ score G (D ∪ S) := by
  induction S using Finset.induction_on with
  | empty => simp [price]
  | @insert j s n ih =>
    obtain ⟨k,d⟩ := disjoint_insert_right.mp sep
    have step := improve G (D := D ∪ s) (j := j) (by simp [k,n])
    rw [union_insert,price,sum_insert n,add_comm (gain _),← add_assoc]
    exact le_trans (add_le_add (ih d) le_rfl) step

theorem score_diff (G : SimpleGraph V) (D S : Finset V) :
    score G (D \ S) + price G (D ∩ S) ≤ score G D := by
  have z : Disjoint (D \ S) (D ∩ S) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have u : D \ S ∪ D ∩ S = D := by
    ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  simpa only [u] using add_sites G z

theorem component_loss (f : Policy G B) (D : Finset V) (q : Word G B) [Fintype B] :
    (block f D q).Bound (score G D - price G (D ∩ active q)) := by
  have h := le_sub_iff_add_le.mpr (score_diff G D (active q))
  exact fun u => (project_bound u).trans (mul_le_mul_of_nonneg_right h (mass_nn u))

end ClockNetwork
