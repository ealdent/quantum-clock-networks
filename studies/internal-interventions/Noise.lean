import Init

/-!
# Excess mass, random constant substitutions and observable calibration

A scenario may specify both an orientation and hidden random choices.
The pointwise excess is the number of consistent assignments minus one,
or its conditional mean.  Nonnegativity and the claimed risk witness are
explicit hypotheses.  The ordered-ring inequalities work with unnormalized
weights.  A normalization criterion is then obtained as a corollary.
-/

namespace Noise

open Lean.Grind

variable {T R : Type} [CommRing R]

def total (f : T → R) : List T → R
  | [] => 0
  | t :: ts => f t + total f ts

def excess (w e : T → R) (ts : List T) : R := total (fun t => w t * e t) ts

def partition (w e : T → R) (ts : List T) : R :=
  total (fun t => w t * (1 + e t)) ts

def risk (w : T → R) (C : T → Bool) (ts : List T) : R :=
  total (fun t => if C t then w t else 0) ts

theorem split_partition (w e : T → R) (ts : List T) :
    partition w e ts = total w ts + excess w e ts := by
  unfold partition excess
  induction ts with
  | nil => simp only [total]; grind
  | cons t ts ih => simp only [total, ih]; grind

/-- Z is common to both observations. Reset has unit mass, relay has
unit mass plus D. The observed contrast eliminates the common denominator. -/
theorem contrast {Z D PF P0 piF pi0 : R}
    (relay : PF * Z = piF * (1 + D)) (reset : P0 * Z = pi0) :
    PF * pi0 - P0 * piF = P0 * piF * D := by
  rw [← reset]
  grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem sum_nonneg (f : T → R) (ts : List T) (pos : ∀ t ∈ ts, 0 ≤ f t) :
    0 ≤ total f ts := by
  induction ts with
  | nil => exact Std.le_refl _
  | cons t ts ih =>
    have h := pos t (List.mem_cons_self ..)
    have h' := ih (fun u hu => pos u (List.mem_cons_of_mem _ hu))
    rw [total]
    grind

theorem total_eq_zero (f : T → R) (ts : List T) (pos : ∀ t ∈ ts, 0 ≤ f t) :
    total f ts = 0 ↔ ∀ t ∈ ts, f t = 0 := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    have h := pos t (List.mem_cons_self ..)
    have tail : ∀ u ∈ ts, 0 ≤ f u := fun u hu => pos u (List.mem_cons_of_mem _ hu)
    have h' := sum_nonneg f ts tail
    rw [total, List.forall_mem_cons, ← ih tail]
    grind

/-- Positive-weight scenarios cannot cancel one another's nonnegative
excess. Zero-weight scenarios impose no constraint. -/
theorem zero_excess_iff {w e : T → R} {ts : List T}
    (hw : ∀ t ∈ ts, 0 ≤ w t) (he : ∀ t ∈ ts, 0 ≤ e t) :
    excess w e ts = 0 ↔ ∀ t ∈ ts, 0 < w t → e t = 0 := by
  unfold excess
  rw [total_eq_zero _ _ (fun t ht => OrderedRing.mul_nonneg (hw t ht) (he t ht))]
  constructor
  · intro h t ht pos
    have p := h t ht
    have n := he t ht
    by_cases zero : e t = 0
    · exact zero
    · have bad := OrderedRing.mul_pos pos (show 0 < e t by grind)
      grind
  · intro h t ht
    by_cases zero : w t = 0
    · rw [zero, Semiring.zero_mul]
    · have n := hw t ht
      rw [h t ht (by grind), Semiring.mul_zero]

theorem normalized_iff {w e : T → R} {ts : List T}
    (normalized : total w ts = 1)
    (hw : ∀ t ∈ ts, 0 ≤ w t) (he : ∀ t ∈ ts, 0 ≤ e t) :
    partition w e ts = 1 ↔ ∀ t ∈ ts, 0 < w t → e t = 0 := by
  rw [← zero_excess_iff hw he, split_partition, normalized]
  grind

/-- A marked scenario incurs at least d excess. -/
theorem scaled_risk {w e : T → R} {ts : List T} {C : T → Bool} {d : R}
    (hw : ∀ t ∈ ts, 0 ≤ w t) (he : ∀ t ∈ ts, 0 ≤ e t)
    (witness : ∀ t ∈ ts, C t = true → d ≤ e t) :
    d * risk w C ts ≤ excess w e ts := by
  unfold risk excess
  induction ts with
  | nil => simp only [total, Semiring.mul_zero]; exact Std.le_refl _
  | cons t ts ih =>
    have head := hw t (List.mem_cons_self ..)
    have tail := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      (fun u hu => he u (List.mem_cons_of_mem _ hu))
      (fun u hu => witness u (List.mem_cons_of_mem _ hu))
    simp only [total, Semiring.left_distrib]
    by_cases c : C t = true
    · rw [if_pos c, CommSemiring.mul_comm d (w t)]
      have h := OrderedRing.mul_le_mul_of_nonneg_left
        (witness t (List.mem_cons_self ..) c) head
      grind
    · rw [if_neg c, Semiring.mul_zero]
      have h := OrderedRing.mul_nonneg head (he t (List.mem_cons_self ..))
      grind

theorem excess_ge_risk {w e : T → R} {ts : List T} {C : T → Bool}
    (hw : ∀ t ∈ ts, 0 ≤ w t) (he : ∀ t ∈ ts, 0 ≤ e t)
    (witness : ∀ t ∈ ts, C t = true → 1 ≤ e t) :
    risk w C ts ≤ excess w e ts := by
  simpa only [Semiring.one_mul] using scaled_risk hw he witness

/-- A relay, a forced zero and a forced one are alternative deterministic
maps. Their probabilities are q, z, p respectively. -/
structure Channel (R : Type) [CommRing R] [LE R] where
  q : R
  z : R
  p : R
  hq : 0 ≤ q
  hz : 0 ≤ z
  hp : 0 ≤ p
  norm : q + z + p = 1

/-- Local activation with probability a, followed by a symmetric output
flip with probability ε. An inactive relay would have output zero. -/
def activated (a ε : R) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε + ε ≤ 1) : Channel R where
  q := a * (1 - 2 * ε)
  z := 1 - a * (1 - 2 * ε) - ε
  p := ε
  hq := OrderedRing.mul_nonneg ha (by grind)
  hz := by
    have x := OrderedRing.mul_nonneg (show 0 ≤ 1 - a by grind)
      (show 0 ≤ 1 - 2 * ε by grind)
    have eq : 1 - a * (1 - 2 * ε) - ε = (1 - a) * (1 - 2 * ε) + ε := by grind
    rw [eq]
    grind
  hp := hε
  norm := by grind

/-- Match the output-one probability at both possible relay inputs. -/
theorem activated_law (a ε : R) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε + ε ≤ 1) (x : Bool) :
    let c := activated a ε ha ha' hε hε'
    (if x then c.q else 0) + c.p =
      if x then a * (1 - ε) + (1 - a) * ε else ε := by
  cases x <;> simp only [activated, Bool.false_eq_true, if_false, if_true] <;> grind

/-- The inactive branch is a noisy reset. -/
theorem inactive_law (ε : R) (hε : 0 ≤ ε) (hε' : ε + ε ≤ 1) :
    (activated 0 ε (Std.le_refl _) OrderedRing.zero_le_one hε hε').q = 0 :=
  Semiring.zero_mul _

abbrev Outcome := Option Bool

/-- Average over independent draws. The list stores which sites draw which
maps. Its order is a summation convention. -/
def average : List (Channel R) → (List Outcome → R) → R
  | [], f => f []
  | c :: cs, f =>
    c.q * average cs (fun r => f (none :: r)) +
    c.z * average cs (fun r => f (some false :: r)) +
    c.p * average cs (fun r => f (some true :: r))

def survival : List (Channel R) → R
  | [] => 1
  | c :: cs => c.q * survival cs

def clear (cs : List (Channel R)) : List Outcome := cs.map (fun _ => none)

omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem constant_average (cs : List (Channel R)) (a : R) :
    average cs (fun _ => a) = a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [average, ih]
    have h := c.norm
    grind

theorem nonneg_average (cs : List (Channel R)) (f : List Outcome → R)
    (pos : ∀ xs, 0 ≤ f xs) : 0 ≤ average cs f := by
  induction cs generalizing f with
  | nil => exact pos []
  | cons c cs ih =>
    have hq := OrderedRing.mul_nonneg c.hq (ih (fun r => f (none :: r)) (fun _ => pos _))
    have hz := OrderedRing.mul_nonneg c.hz (ih (fun r => f (some false :: r)) (fun _ => pos _))
    have hp := OrderedRing.mul_nonneg c.hp (ih (fun r => f (some true :: r)) (fun _ => pos _))
    rw [average]
    grind

theorem all_relay_lower (cs : List (Channel R)) (f : List Outcome → R)
    (pos : ∀ xs, 0 ≤ f xs) (hit : 1 ≤ f (clear cs)) :
    survival cs ≤ average cs f := by
  induction cs generalizing f with
  | nil => exact hit
  | cons c cs ih =>
    have hq := OrderedRing.mul_le_mul_of_nonneg_left
      (ih (fun r => f (none :: r)) (fun _ => pos _) hit) c.hq
    have hz := OrderedRing.mul_nonneg c.hz
      (nonneg_average cs (fun r => f (some false :: r)) (fun _ => pos _))
    have hp := OrderedRing.mul_nonneg c.hp
      (nonneg_average cs (fun r => f (some true :: r)) (fun _ => pos _))
    rw [average, survival]
    grind

/-- The all-relay indicator has precisely the product mass. This witnesses
sharpness when it equals the excess of the scenario. -/
def allRelay : List Outcome → R
  | [] => 1
  | none :: xs => allRelay xs
  | some _ :: _ => 0

omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem sharp (cs : List (Channel R)) :
    average cs allRelay = survival cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [average, allRelay, constant_average, survival, ih]
    grind

omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem identical_survival (c : Channel R) (n : Nat) :
    survival (List.replicate n c) = c.q ^ n := by
  induction n with
  | zero => simp only [List.replicate_zero, survival, Semiring.pow_zero]
  | succ n ih =>
    rw [List.replicate_succ, survival, ih, Semiring.pow_succ, CommSemiring.mul_comm]

/-- Average conditional excess in each orientation before weighting by
the prior over orientations. -/
def noisy (cs : List (Channel R)) (e : T → List Outcome → R) (t : T) : R :=
  average cs (e t)

theorem noisy_bound {w : T → R} {C : T → Bool} {e : T → List Outcome → R}
    {ts : List T} (cs : List (Channel R)) (hw : ∀ t ∈ ts, 0 ≤ w t)
    (he : ∀ t ∈ ts, ∀ xs, 0 ≤ e t xs)
    (witness : ∀ t ∈ ts, C t = true → 1 ≤ e t (clear cs)) :
    survival cs * risk w C ts ≤ excess w (noisy cs e) ts :=
  scaled_risk hw (fun t ht => nonneg_average cs _ (he t ht))
    (fun t ht h => all_relay_lower cs _ (he t ht) (witness t ht h))

/-- The survival bound in terms of directly observed and nominal
probabilities. Z can include the contributions of all other settings. -/
theorem observable_bound {w : T → R} {C : T → Bool} {e : T → List Outcome → R}
    {ts : List T} (cs : List (Channel R)) (hw : ∀ t ∈ ts, 0 ≤ w t)
    (he : ∀ t ∈ ts, ∀ xs, 0 ≤ e t xs)
    (witness : ∀ t ∈ ts, C t = true → 1 ≤ e t (clear cs))
    {Z PF P0 piF pi0 : R} (h0 : 0 ≤ P0) (hf : 0 ≤ piF)
    (relay : PF * Z = piF * (1 + excess w (noisy cs e) ts))
    (reset : P0 * Z = pi0) :
    P0 * piF * (survival cs * risk w C ts) ≤ PF * pi0 - P0 * piF := by
  rw [contrast relay reset]
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (noisy_bound cs hw he witness) (OrderedRing.mul_nonneg h0 hf)

omit [Std.LawfulOrderLT R] in
theorem survival_pos (cs : List (Channel R)) (pos : ∀ c ∈ cs, 0 < c.q) :
    0 < survival cs := by
  induction cs with
  | nil => exact OrderedRing.zero_lt_one
  | cons c cs ih =>
    exact OrderedRing.mul_pos (pos _ (List.mem_cons_self ..))
      (ih (fun a ha => pos a (List.mem_cons_of_mem _ ha)))

/-- If all relays can survive, a normalized relay law forbids any marked
orientation with positive weight. -/
theorem normalized_no_risk {w : T → R} {C : T → Bool} {e : T → List Outcome → R}
    {ts : List T} (cs : List (Channel R)) (pos : ∀ c ∈ cs, 0 < c.q)
    (prior : total w ts = 1) (hw : ∀ t ∈ ts, 0 ≤ w t)
    (he : ∀ t ∈ ts, ∀ xs, 0 ≤ e t xs)
    (witness : ∀ t ∈ ts, C t = true → 1 ≤ e t (clear cs))
    (relay : partition w (noisy cs e) ts = 1) :
    ∀ t ∈ ts, 0 < w t → C t = false := by
  intro t ht wt
  have eq := (normalized_iff prior hw
    (show ∀ u ∈ ts, 0 ≤ noisy cs e u from
      fun u hu => nonneg_average cs _ (he u hu))).mp relay t ht wt
  by_cases h : C t = true
  · have lower : survival cs ≤ noisy cs e t :=
      all_relay_lower cs _ (he t ht) (witness t ht h)
    have positive := survival_pos cs pos
    grind
  · exact Bool.eq_false_iff.mpr h

/-- Cut a directed ring on one wire. Propagate its candidate bit through
the deterministic sites and test the returning bit against the candidate.
The ordering convention here lists the last site first. -/
def around : List Outcome → Bool → Bool
  | [], x => x
  | none :: xs, x => around xs x
  | some b :: _, _ => b

def ringCount (xs : List Outcome) : R :=
  (if around xs false = false then 1 else 0) +
  (if around xs true = true then 1 else 0)

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem ring_count (xs : List Outcome) :
    (ringCount xs : R) = 1 + allRelay xs := by
  induction xs with
  | nil => simp [ringCount, around, allRelay]
  | cons x xs ih =>
    cases x with
    | none => exact ih
    | some b =>
      cases b <;> simp [ringCount, around, allRelay] <;> grind

/- On a ring the excess bound is attained. For a zero-length list, the
formal convention is an identity wire closed directly onto itself. -/
omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem ring_exact (cs : List (Channel R)) :
    average cs (fun xs => ringCount xs - 1) = survival cs := by
  have eq : (fun xs => (ringCount xs : R) - 1) = allRelay := by
    funext xs
    rw [ring_count]
    grind
  rw [eq, sharp]

theorem uniform_ring (a ε : R) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε + ε ≤ 1) (n : Nat) :
    average (List.replicate n (activated a ε ha ha' hε hε'))
      (fun xs => ringCount xs - 1) = (a * (1 - 2 * ε)) ^ n := by
  rw [ring_exact, identical_survival]
  rfl

end Noise
