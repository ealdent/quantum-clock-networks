import ClockFlow.Order

/-!
For arbitrary vector amplitudes the same simultaneous equations factor as
links. Both implications are needed: there are no hidden endpoint equations.
-/
noncomputable section
namespace ClockFlow
variable {P E : Type*} [AddCommGroup E] [Module ℂ E]
    {K : Matrix P P ℂ} {c : ℂ} {l : List P}

/-- The amplitude sent out by one contact agrees with that received by
the next. This predicate is used only *after* inferring a list. -/
def Links (c : ℂ) (x w : P → E) : List P → E → E → Prop
  | [], u, v => v = u
  | i :: t, u, v => x i - c • w i = u ∧ Links c x w t (x i + c • w i) v

def table (K : Matrix P P ℂ) (w : P → E) (l : List P) (i : P) :=
  (l.map fun j => K i j • w j).sum

theorem table_head (i : P) (w : P → E) (d : K i i = 0)
    (hi : ∀ j ∈ l, K i j = c ∧ K j i = -c) :
    table K w (i :: l) i = c • (l.map w).sum := by
  simp only [table, List.map_cons, List.sum_cons, d, zero_smul, zero_add,
    List.smul_sum, List.map_map, Function.comp_def]
  congr 1
  exact List.map_congr_left fun j hj => by rw [(hi j hj).1]

theorem links_iff (d : ∀ i, K i i = 0)
    (hl : l.Pairwise (fun i j => K i j = c ∧ K j i = -c))
    (x w : P → E) (u v : E) :
    Links c x w l u v ↔ v = u + (2*c) • (l.map w).sum ∧
      ∀ i ∈ l, x i = u + c • (l.map w).sum - table K w l i := by
  induction l generalizing u with
  | nil => simp [Links]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp hl
    rw [Links, ih ht, List.map_cons, List.sum_cons]
    have head := table_head i w (d i) hi
    have tail : ∀ j ∈ l, table K w (i :: l) j = (-c) • w i + table K w l j := by
      intro j hj
      simp only [table, List.map_cons, List.sum_cons, (hi j hj).2]
    constructor
    · rintro ⟨h, hv, hx⟩
      have he := sub_eq_iff_eq_add.mp h
      refine ⟨?_, ?_⟩
      · rw [hv, he]
        module
      intro j hj
      rcases List.mem_cons.mp hj with e | hj'
      · subst j
        rw [he, head]
        module
      · rw [hx j hj', he, tail j hj']
        module
    · rintro ⟨hv,hx⟩
      have he : x i = u + c • w i := by
        rw [hx i (by simp), head]
        module
      refine ⟨by rw [he]; abel, ?_, ?_⟩
      · rw [hv, he]
        module
      intro j hj
      rw [hx j (List.mem_cons_of_mem i hj), he, tail j hj]
      module

omit [Module ℂ E] in
theorem full_sum [Fintype P] (nodup : l.Nodup) (all : ∀ i, i ∈ l) (w : P → E) :
    (l.map w).sum = ∑ i, w i := by
  classical
  have e : l.toFinset = Finset.univ := by ext i; simp [all]
  rw [← List.sum_toFinset w nodup, e]

theorem Line.links [Fintype P] (h : Line K c l) (x w : P → E) (u v : E) :
    Links c x w l u v ↔ v = u + (2*c) • (∑ i, w i) ∧
      ∀ i, x i = u + c • (∑ i, w i) - act K w i := by
  rw [links_iff h.diag h.pairs, full_sum h.nodup h.covers w]
  apply and_congr_right'
  apply forall_congr'
  intro i
  simp only [h.covers, true_implies, table, act, full_sum h.nodup h.covers]

/-- Close at the reference. Cancellation uses c ≠ 0.
In the degenerate case the correct law is zero_iff in Constraint.lean. -/
theorem Line.ring [Fintype P] (h : Line K c l) (hc : c ≠ 0)
    (o : E) (x : P → E) (wo : E) (w : P → E) :
    Balanced K o x wo w ↔ Links c x w l (o + c • wo) (o - c • wo) := by
  rw [h.links, Balanced]
  constructor
  · rintro ⟨hw,hx⟩
    rw [add_eq_zero_iff_eq_neg] at hw
    rw [hw]
    constructor
    · module
    · intro i
      rw [hx]
      module
  · rintro ⟨hv,hx⟩
    have eq : (2*c) • (wo + ∑ i, w i) = 0 := by
      calc
        _ = (o + c • wo + (2*c) • ∑ i, w i) - (o - c • wo) := by module
        _ = 0 := by rw [← hv, sub_self]
    have hw := (smul_eq_zero.mp eq).resolve_left (mul_ne_zero two_ne_zero hc)
    refine ⟨hw, fun i => ?_⟩
    rw [hx i, add_eq_zero_iff_eq_neg.mp hw]
    module

end ClockFlow
