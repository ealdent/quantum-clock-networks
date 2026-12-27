import Init

/-!
Support combinatorics of a finite set of ports.

The type T indexes the nonzero terms in an operator expansion. I t p and O t p
mean respectively that t is nonidentity on the input and output of port p.
Neither amplitudes nor positivity enter here. A scalar term has empty supports.
The family of terms need not be finite. The ports are Fin n.
-/

namespace ClockCover

variable {T : Type} {n : Nat} (I O : T → Fin n → Prop)

/-- Some output is active and every input used by S is also used as an output
somewhere in S. An isolated scalar is never a blocker. -/
def Blocks (S : T → Prop) : Prop :=
  (∃ p t, S t ∧ O t p) ∧
  (∀ t, S t → ∀ p, I t p → ∃ u, S u ∧ O u p)

/-- The last active port of every nonscalar term has input activity only.
Ranks are injective, with 0 the first and n − 1 the last. -/
def Ordered : Prop :=
  ∃ r : Fin n → Nat, (∀ p, r p < n) ∧
    (∀ p q, r p = r q → p = q) ∧
    ∀ t p, (I t p ∨ O t p) →
      (∀ q, (I t q ∨ O t q) → r q ≤ r p) → I t p ∧ ¬O t p

private theorem allPorts (p : Fin n) : p ∈ List.finRange n := by
  have h : p.val < (List.finRange n).length := by simp
  simpa using List.getElem_mem h

private theorem maximumRank (P : Fin n → Prop) (r : Fin n → Nat)
    (h : ∃ p, P p) : ∃ p, P p ∧ ∀ q, P q → r q ≤ r p := by
  classical
  let l := (List.finRange n).filter (fun p => decide (P p))
  have mem (p : Fin n) : p ∈ l ↔ P p := by simp [l, allPorts]
  cases e : (l.map r).max? with
  | none =>
    obtain ⟨p, hp⟩ := h
    have hm : r p ∈ l.map r := List.mem_map.mpr ⟨p, (mem p).mpr hp, rfl⟩
    rw [List.max?_eq_none_iff.mp e] at hm
    exact False.elim (List.not_mem_nil hm)
  | some x =>
    obtain ⟨hx, hmax⟩ := List.max?_eq_some_iff.mp e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨p, (mem p).mp hp, fun q hq =>
      hmax _ (List.mem_map.mpr ⟨q, (mem q).mpr hq, rfl⟩)⟩

/-- A maximal output in a blocking family would be a last active port of
one of its own terms. -/
theorem ordered_excludes_block (h : Ordered I O) {S : T → Prop}
    (b : Blocks I O S) : False := by
  obtain ⟨r, _, _, last⟩ := h
  obtain ⟨p, ⟨t, ht, ho⟩, hmax⟩ :=
    maximumRank (fun p => ∃ t, S t ∧ O t p) r b.1
  have top : ∀ q, I t q ∨ O t q → r q ≤ r p := by
    intro q hq
    cases hq with
    | inl hi => exact hmax q (b.2 t ht q hi)
    | inr hout => exact hmax q ⟨t, ht, hout⟩
  exact (last t p (.inr ho) top).2 ho

/-- With no blocker, any nonempty set of remaining ports has a port that
cannot be an output of a term with all inputs still in that set. -/
theorem sink (h : ¬∃ S, Blocks I O S) (l : List (Fin n)) (hne : l ≠ []) :
    ∃ p, p ∈ l ∧ ∀ t, (∀ q, I t q → q ∈ l) → ¬O t p := by
  classical
  apply Classical.byContradiction
  intro bad
  let S := fun t => ∀ q, I t q → q ∈ l
  have step (p) (hp : p ∈ l) : ∃ t, S t ∧ O t p := by
    apply Classical.byContradiction
    intro nope
    exact bad ⟨p, hp, fun t ht ho => nope ⟨t, ht, ho⟩⟩
  obtain ⟨p, hp⟩ := l.exists_mem_of_ne_nil hne
  exact h ⟨S, ⟨p, step p hp⟩, fun _ ht q hq => step q (ht q hq)⟩

/-- The partial order construction assigns the sink the largest unused rank.
Every output still present has a later input if the term's inputs all remain. -/
private theorem peel (h : ¬∃ S, Blocks I O S) (k : Nat) (l : List (Fin n))
    (bound : l.length ≤ k) :
    ∃ r : Fin n → Nat, (∀ p, p ∈ l → r p < l.length) ∧
      (∀ p, p ∈ l → ∀ q, q ∈ l → r p = r q → p = q) ∧
      ∀ t, (∀ q, I t q → q ∈ l) → ∀ p, p ∈ l → O t p →
        ∃ q, I t q ∧ r p < r q := by
  classical
  induction k generalizing l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    by_cases hnil : l = []
    · subst l
      exact ⟨fun _ => 0, by simp⟩
    obtain ⟨s, hs, notOut⟩ := sink I O h l hnil
    have lt := List.length_pos_of_mem hs
    have len := List.length_erase_of_mem hs
    obtain ⟨r, hr, inj, later⟩ := ih (l.erase s) (by omega)
    let R := fun p => if p = s then (l.erase s).length else r p
    have eqS : R s = (l.erase s).length := by simp [R]
    have eqP (p) (hp : p ≠ s) : R p = r p := by simp [R, hp]
    have small (p) (hp : p ∈ l) (ne : p ≠ s) : R p < R s := by
      rw [eqS, eqP p ne]
      exact hr p ((List.mem_erase_of_ne ne).mpr hp)
    refine ⟨R, ?_, ?_, ?_⟩
    · intro p hp
      by_cases ne : p = s
      · rw [ne, eqS]
        omega
      · have := small p hp ne
        omega
    · intro p hp q hq he
      by_cases ps : p = s
      · subst p
        by_cases qs : q = s
        · exact qs.symm
        · exact False.elim ((Nat.ne_of_lt (small q hq qs)) he.symm)
      by_cases qs : q = s
      · subst q
        exact False.elim ((Nat.ne_of_lt (small p hp ps)) he)
      rw [eqP p ps, eqP q qs] at he
      exact inj p ((List.mem_erase_of_ne ps).mpr hp)
        q ((List.mem_erase_of_ne qs).mpr hq) he
    · intro t ht p hp ho
      have ps : p ≠ s := fun e => notOut t ht (e ▸ ho)
      by_cases hi : I t s
      · exact ⟨s, hi, small p hp ps⟩
      have ne (q) (hq : I t q) : q ≠ s := fun e => hi (e ▸ hq)
      have rem (q) (hq : I t q) := (List.mem_erase_of_ne (ne q hq)).mpr (ht q hq)
      obtain ⟨q, hq, ltq⟩ := later t rem p ((List.mem_erase_of_ne ps).mpr hp) ho
      exact ⟨q, hq, by rw [eqP p ps, eqP q (ne q hq)]; exact ltq⟩

/-- Absence of a blocking family constructs a total order on the ports. -/
theorem ordered_of_no_block (h : ¬∃ S, Blocks I O S) : Ordered I O := by
  obtain ⟨r, hr, inj, later⟩ := peel I O h n (List.finRange n) (by simp)
  refine ⟨r, fun p => ?_, fun p q => inj p (allPorts p) q (allPorts q), ?_⟩
  · simpa only [List.length_finRange] using hr p (allPorts p)
  intro t p active top
  have no : ¬O t p := by
    intro out
    obtain ⟨q, hq, lt⟩ := later t (fun q _ => allPorts q) p (allPorts p) out
    exact Nat.not_lt_of_ge (top q (.inl hq)) lt
  exact ⟨active.resolve_right no, no⟩

theorem block_iff_no_order : (∃ S, Blocks I O S) ↔ ¬Ordered I O := by
  constructor
  · rintro ⟨S, h⟩ ord
    exact ordered_excludes_block I O ord h
  · intro h
    exact Classical.byContradiction (fun no => h (ordered_of_no_block I O no))

/-- Pick at most one term per port, preserving the union of output supports. -/
private theorem selectOutputs (S : T → Prop) (l : List (Fin n)) :
    ∃ ts : List T, ts.length ≤ l.length ∧ (∀ t, t ∈ ts → S t) ∧
      ∀ p, p ∈ l → (∃ t, S t ∧ O t p) → ∃ t, t ∈ ts ∧ O t p := by
  classical
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons p l ih =>
    obtain ⟨ts, len, sub, old⟩ := ih
    by_cases h : ∃ t, S t ∧ O t p
    · obtain ⟨u, hu, out⟩ := h
      refine ⟨u :: ts, by simpa using len, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | mem
        · exact hu
        · exact sub t mem
      · intro q hq existsQ
        rcases List.mem_cons.mp hq with rfl | mem
        · exact ⟨u, List.mem_cons_self, out⟩
        · obtain ⟨t, ht, htq⟩ := old q mem existsQ
          exact ⟨t, List.mem_cons_of_mem _ ht, htq⟩
    · refine ⟨ts, by simp; omega, sub, ?_⟩
      intro q hq existsQ
      rcases List.mem_cons.mp hq with rfl | mem
      · exact False.elim (h existsQ)
      · exact old q mem existsQ

/-- The selected subfamily still blocks since no output has been lost.
Repeated terms in the list cause no change to support and count toward n. -/
theorem extract_block {S : T → Prop} (h : Blocks I O S) :
    ∃ ts : List T, ts.length ≤ n ∧ (∀ t, t ∈ ts → S t) ∧
      Blocks I O (fun t => t ∈ ts) := by
  obtain ⟨ts, len, sub, keep⟩ := selectOutputs O S (List.finRange n)
  obtain ⟨p, hp⟩ := h.1
  rw [List.length_finRange] at len
  exact ⟨ts, len, sub, ⟨p, keep p (allPorts p) hp⟩,
    fun t ht q hq => keep q (allPorts q) (h.2 t (sub t ht) q hq)⟩

/-- Main finite certificate. A fixed order fails exactly when a list of
at most n supported terms covers all its input activity with output activity. -/
theorem short_block_iff_no_order :
    (∃ ts : List T, ts.length ≤ n ∧ Blocks I O (fun t => t ∈ ts)) ↔ ¬Ordered I O := by
  constructor
  · rintro ⟨ts, _, h⟩ ord
    exact ordered_excludes_block I O ord h
  · intro h
    obtain ⟨_, b⟩ := (block_iff_no_order I O).mpr h
    obtain ⟨ts, len, _, ok⟩ := extract_block I O b
    exact ⟨ts, len, ok⟩


/-- Reuse a supported term when a test calls for exactly n factors. -/
theorem exact_block_iff_no_order :
    (∃ ts : List T, ts.length = n ∧ Blocks I O (fun t => t ∈ ts)) ↔ ¬Ordered I O := by
  constructor
  · rintro ⟨ts, _, h⟩ ord
    exact ordered_excludes_block I O ord h
  · intro h
    obtain ⟨ts, len, b⟩ := (short_block_iff_no_order I O).mpr h
    obtain ⟨p, u, hu, ho⟩ := b.1
    let us := ts ++ List.replicate (n - ts.length) u
    have same (t) : t ∈ us ↔ t ∈ ts := by
      simp only [us, List.mem_append, List.mem_replicate]
      exact ⟨fun ht => ht.elim id (fun e => e.2.symm ▸ hu), Or.inl⟩
    refine ⟨us, ?_, ⟨p, u, (same u).mpr hu, ho⟩, ?_⟩
    · simp only [us, List.length_append, List.length_replicate]
      omega
    · intro t ht q hi
      obtain ⟨v, hv, out⟩ := b.2 t ((same t).mp ht) q hi
      exact ⟨v, (same v).mpr hv, out⟩

/-- Adjacent pairs of a term and its partner with opposite charge. -/
def paired (adj : T → T) : List T → List T
  | [] => []
  | t :: ts => t :: adj t :: paired adj ts

theorem paired_length (adj : T → T) (ts : List T) :
    (paired adj ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [paired, List.length_cons, ih]
    omega

theorem paired_mem (adj : T → T) (ts : List T) (t : T) :
    t ∈ paired adj ts ↔ t ∈ ts ∨ ∃ u, u ∈ ts ∧ t = adj u := by
  induction ts with
  | nil => simp [paired]
  | cons u ts ih =>
    simp only [paired, List.mem_cons, ih]
    constructor
    · rintro (e | e | ht | ⟨v, hv, e⟩)
      · exact .inl (.inl e)
      · exact .inr ⟨u, .inl rfl, e⟩
      · exact .inl (.inr ht)
      · exact .inr ⟨v, .inr hv, e⟩
    · rintro ((e | ht) | ⟨v, (e | hv), eq⟩)
      · exact .inl e
      · exact .inr (.inr (.inl ht))
      · subst v
        exact .inr (.inl eq)
      · exact .inr (.inr (.inr ⟨v, hv, eq⟩))

theorem paired_neutral (adj : T → T) (charge : T → Int)
    (neg : ∀ t, charge (adj t) = -charge t) (ts : List T) :
    ((paired adj ts).map charge).sum = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [paired, List.map_cons, List.sum_cons, ih, neg]
    omega

/-- If taking an adjoint preserves input support and reverses all port
charges, pairing a blocker with its adjoints witnesses the failure at 2n.
The converse needs only blocking. Charge coordinates use integer units. -/
theorem neutral_block_iff_no_order (adj : T → T) (charge : Fin n → T → Int)
    (support : ∀ t p, I (adj t) p → I t p)
    (neg : ∀ p t, charge p (adj t) = -charge p t) :
    (∃ ts : List T, ts.length = 2 * n ∧ Blocks I O (fun t => t ∈ ts) ∧
      ∀ p, (ts.map (charge p)).sum = 0) ↔ ¬Ordered I O := by
  constructor
  · rintro ⟨ts, _, b, _⟩ ord
    exact ordered_excludes_block I O ord b
  · intro h
    obtain ⟨ts, len, b⟩ := (exact_block_iff_no_order I O).mpr h
    have incl (t) (ht : t ∈ ts) : t ∈ paired adj ts := (paired_mem adj ts t).mpr (.inl ht)
    obtain ⟨p, u, hu, ho⟩ := b.1
    refine ⟨paired adj ts, by rw [paired_length, len], ⟨⟨p, u, incl u hu, ho⟩, ?_⟩,
      fun q => paired_neutral adj (charge q) (neg q) ts⟩
    intro t ht q hi
    have old : ∃ v, v ∈ ts ∧ O v q := by
      rcases (paired_mem adj ts t).mp ht with mem | ⟨v, hv, rfl⟩
      · exact b.2 t mem q hi
      · exact b.2 v hv q (support v q hi)
    obtain ⟨v, hv, hout⟩ := old
    exact ⟨v, incl v hv, hout⟩

end ClockCover
