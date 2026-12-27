import Init

/-!
A path of n sites acts on n+1 carriers. Site i exchanges carriers i and
i+1. The left and right private registers are at positions 0 and n.
The proof covers arbitrary schedules with no reuse and both directions.
Positions above n are unused. There is no assumption on the interior
carrier values for the change-of-setting results.
-/
namespace Relay

abbrev Carriers := Nat → Bool

def hop (i j : Nat) : Nat :=
  if j = i then i+1 else if j = i+1 then i else j

def swap (i : Nat) (c : Carriers) : Carriers := fun j => c (hop i j)

def run (s : List Nat) (c : Carriers) : Carriers :=
  s.foldl (fun a i => swap i a) c

def travel (s : List Nat) (j : Nat) : Nat :=
  s.foldl (fun k i => hop i k) j

def pulse (p : Nat) : Carriers := fun j => decide (j = p)

def Allowed (n : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ ∀ i ∈ s, i < n

theorem hop_involution (i j : Nat) : hop i (hop i j) = j := by
  unfold hop
  grind

theorem swap_involution (i : Nat) (c : Carriers) : swap i (swap i c) = c := by
  funext j
  simp only [swap, hop_involution]

theorem run_cons (s : List Nat) (c : Carriers) (i : Nat) :
    run (i :: s) c = run s (swap i c) := rfl

theorem travel_cons (s : List Nat) (i j : Nat) :
    travel (i :: s) j = travel s (hop i j) := rfl

theorem travel_last (s : List Nat) (i j : Nat) :
    travel (s ++ [i]) j = hop i (travel s j) := by
  simp [travel, List.foldl_append]

theorem undo (s : List Nat) (j : Nat) : travel s.reverse (travel s j) = j := by
  induction s generalizing j with
  | nil => rfl
  | cons i s ih => rw [List.reverse_cons, travel_last, travel_cons, ih, hop_involution]

theorem source_of (s : List Nat) (c : Carriers) (j : Nat) :
    run s c j = c (travel s.reverse j) := by
  induction s generalizing c with
  | nil => rfl
  | cons i s ih =>
    rw [run_cons, ih, List.reverse_cons, travel_last]
    rfl

theorem travel_iff (s : List Nat) (i j : Nat) :
    travel s.reverse j = i ↔ travel s i = j := by
  constructor
  · intro h
    rw [← h]
    simpa only [List.reverse_reverse] using undo s.reverse j
  · intro h
    rw [← h, undo]

theorem pulse_iff (s : List Nat) (i j : Nat) :
    run s (pulse i) j = true ↔ travel s i = j := by
  rw [source_of]
  simp only [pulse, decide_eq_true_eq, travel_iff s i j]

theorem hop_bound (i j : Nat) : hop i j ≤ j+1 := by
  unfold hop
  grind

theorem hop_fast (i j : Nat) : hop i j = j+1 ↔ i = j := by
  unfold hop
  grind

theorem speed (s : List Nat) (j : Nat) : travel s j ≤ j + s.length := by
  induction s generalizing j with
  | nil => simp [travel]
  | cons i s ih =>
    rw [travel_cons, List.length_cons]
    have h := ih (hop i j)
    have h' := hop_bound i j
    omega

/-- Saturating the unit speed bound forces each successive swap. -/
theorem fastest (s : List Nat) (j : Nat) :
    travel s j = j + s.length ↔ s = List.range' j s.length := by
  induction s generalizing j with
  | nil => simp [travel]
  | cons i s ih =>
    rw [travel_cons, List.length_cons, List.range'_succ, List.cons.injEq]
    constructor
    · intro h
      have h₁ := speed s (hop i j)
      have h₂ := hop_bound i j
      have e : hop i j = j+1 := by omega
      refine ⟨(hop_fast i j).mp e, (ih (j+1)).mp ?_⟩
      rw [e] at h
      omega
    · rintro ⟨e, f⟩
      rw [(hop_fast i j).mpr e, (ih (j+1)).mpr f]
      omega

theorem subset_length {s t : List Nat} (nd : s.Nodup) (sub : s ⊆ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons i s ih =>
    obtain ⟨a, b, ht⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    subst t
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp nd
    have next : s ⊆ a ++ b := by
      intro j hj
      have h := sub (List.mem_cons_of_mem i hj)
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simpa [List.mem_append, ne] using h
    have len := ih hs next
    simp only [List.length_append, List.length_cons] at *
    omega

theorem schedule_bound {n : Nat} {s : List Nat} (valid : Allowed n s) : s.length ≤ n := by
  have sub : s ⊆ List.range n := fun {i} hi => List.mem_range.mpr (valid.2 i hi)
  simpa only [List.length_range] using subset_length valid.1 sub

theorem right_motion {n : Nat} {s : List Nat} (valid : Allowed n s) :
    travel s 0 = n ↔ s = List.range n := by
  have h := fastest s 0
  rw [Nat.zero_add, ← List.range_eq_range'] at h
  constructor
  · intro e
    have len := schedule_bound valid
    have bound := speed s 0
    have eq : s.length = n := by omega
    rw [eq] at h
    exact h.mp e
  · intro e
    have eq : s.length = n := by rw [e, List.length_range]
    rw [eq] at h
    exact h.mpr e

theorem left_motion {n : Nat} {s : List Nat} (valid : Allowed n s) :
    travel s n = 0 ↔ s = (List.range n).reverse := by
  have rv : Allowed n s.reverse :=
    ⟨(List.reverse_perm s).nodup_iff.mpr valid.1,
      fun i hi => valid.2 i (List.mem_reverse.mp hi)⟩
  rw [← travel_iff s n 0, right_motion rv]
  exact ⟨fun h => by rw [← h, List.reverse_reverse],
    fun h => by rw [h, List.reverse_reverse]⟩

theorem right_delivery {n : Nat} {s : List Nat} (valid : Allowed n s) :
    run s (pulse 0) n = true ↔ s = List.range n := by
  rw [pulse_iff, right_motion valid]

theorem left_delivery {n : Nat} {s : List Nat} (valid : Allowed n s) :
    run s (pulse n) 0 = true ↔ s = (List.range n).reverse := by
  rw [pulse_iff, left_motion valid]

theorem perturb_iff (s : List Nat) (i j : Nat) (a b : Carriers)
    (diff : a i ≠ b i) (same : ∀ k, k ≠ i → a k = b k) :
    run s a j ≠ run s b j ↔ travel s i = j := by
  rw [source_of, source_of, ← travel_iff s i j]
  constructor
  · intro ne
    exact Classical.byContradiction (fun h => ne (same _ h))
  · intro h
    rw [h]
    exact diff

theorem right_change {n : Nat} {s : List Nat} (valid : Allowed n s)
    {a b : Carriers} (diff : a 0 ≠ b 0) (same : ∀ k, k ≠ 0 → a k = b k) :
    run s a n ≠ run s b n ↔ s = List.range n := by
  rw [perturb_iff s 0 n a b diff same, right_motion valid]

theorem left_change {n : Nat} {s : List Nat} (valid : Allowed n s)
    {a b : Carriers} (diff : a n ≠ b n) (same : ∀ k, k ≠ n → a k = b k) :
    run s a 0 ≠ run s b 0 ↔ s = (List.range n).reverse := by
  rw [perturb_iff s n 0 a b diff same, left_motion valid]

/-- When there are at least two sites, a single schedule cannot transmit
    both ways. This does not forbid a mixture of the two schedules. -/
theorem one_way {n : Nat} {s : List Nat} (valid : Allowed n s) (size : 2 ≤ n) :
    ¬ (run s (pulse 0) n = true ∧ run s (pulse n) 0 = true) := by
  rw [right_delivery valid, left_delivery valid]
  rintro ⟨rfl, h⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  have h₁ : List.range (k+2) = 0 :: List.range' 1 (k+1) := by
    rw [List.range_eq_range', List.range'_succ]
  have h₂ : (List.range (k+2)).reverse = (k+1) :: (List.range (k+1)).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  rw [h₂, h₁] at h
  have bad := (List.cons.inj h).1
  omega

end Relay
