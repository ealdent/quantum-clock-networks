import Init

/-!
# Cyclic supports with quantized transition frequencies

The finite counting problem after expansion of a tensor power. Each factor
is either scalar or carries one oriented edge mode with one of two signs.
Only the first n coordinates of functions on ℕ are used. Coverage and
charge balance are stated locally, including the wraparound edge.

This file deals with the support and frequency arithmetic. The quantum
argument that relates these predicates to channel normalization is separate.
-/

namespace GapRing

/-- A pair of multiplicities on each edge, plus identity factors. -/
structure Counts where
  pos : Nat → Nat
  neg : Nat → Nat
  scalars : Nat

def weight (x : Counts) (i : Nat) := x.pos i + x.neg i

def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total w k + w k

def copies (n : Nat) (x : Counts) := total (weight x) n + x.scalars

def nextPort (n i : Nat) := if i + 1 < n then i + 1 else 0

/-- Each occupied edge has its source at its output port and its target
at the next port's input. A nontrivial product blocks exactly when each
such target is also the source of an occupied edge. -/
def Blocks (n : Nat) (x : Counts) : Prop :=
  (∃ i, i < n ∧ 0 < weight x i) ∧
  ∀ i, i < n → 0 < weight x i → 0 < weight x (nextPort n i)

def flux (gap : Nat → Nat) (x : Counts) (i : Nat) : Int :=
  (gap i : Int) * ((x.pos i : Int) - (x.neg i : Int))

/-- Zero net local frequency requires matching incident fluxes. -/
def Neutral (n : Nat) (gap : Nat → Nat) (x : Counts) : Prop :=
  ∀ i, i < n → flux gap x i = flux gap x (nextPort n i)

/-- Iterating the successor of any occupied edge eventually covers the
last edge and hence edge zero. The remaining edges follow by induction. -/
theorem allOccupied {n : Nat} {x : Counts} (h : Blocks n x) :
    ∀ i, i < n → 0 < weight x i := by
  obtain ⟨⟨j, hj, hp⟩, hs⟩ := h
  have tail : ∀ k, j + k < n → 0 < weight x (j + k) := by
    intro k
    induction k with
    | zero => exact fun _ => hp
    | succ k ih =>
      intro hk
      have ht : j + k + 1 < n := hk
      have h' := hs (j + k) (by omega) (ih (by omega))
      rw [nextPort, if_pos ht] at h'
      exact h'
  have hl : 0 < weight x (n - 1) := by
    have hh := tail (n - 1 - j) (by omega)
    rwa [show j + (n - 1 - j) = n - 1 by omega] at hh
  have hz : 0 < weight x 0 := by
    have hh := hs (n - 1) (by omega) hl
    simpa [nextPort, show ¬ (n - 1 + 1 < n) by omega] using hh
  intro i
  induction i with
  | zero => exact fun _ => hz
  | succ i ih =>
    intro hi
    have hh := hs i (by omega) (ih (by omega))
    simpa [nextPort, show i + 1 < n from hi] using hh

theorem constantFlux {n : Nat} {gap : Nat → Nat} {x : Counts}
    (h : Neutral n gap x) : ∀ i, i < n → flux gap x i = flux gap x 0 := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have hh := h i (by omega)
    rw [nextPort, if_pos (show i + 1 < n from hi)] at hh
    exact hh.symm.trans (ih (by omega))

theorem totalBound {w : Nat → Nat} {k a b : Nat}
    (h0 : a ≤ w 0) (ht : ∀ i, i < k → b ≤ w (i + 1)) :
    a + k * b ≤ total w (k + 1) := by
  induction k with
  | zero => simpa [total]
  | succ k ih =>
    have hm := ih (fun i hi => ht i (by omega))
    have hl := ht k (by omega)
    rw [Nat.succ_mul, total]
    omega

theorem totalFormula {w : Nat → Nat} {k a b : Nat}
    (h0 : w 0 = a) (ht : ∀ i, i < k → w (i + 1) = b) :
    total w (k + 1) = a + k * b := by
  induction k with
  | zero => simp [total, h0]
  | succ k ih =>
    rw [total, ih (fun i hi => ht i (by omega)), ht k (by omega),
        Nat.succ_mul, Nat.add_assoc]

/-- Without any frequency restrictions an occupied ring needs n copies. -/
theorem unrestrictedBound {n : Nat} {x : Counts} (h : Blocks n x) :
    n ≤ copies n x := by
  have hh := allOccupied h
  obtain ⟨⟨i, hi, _⟩, _⟩ := h
  cases n with
  | zero => omega
  | succ k =>
    have ht := totalBound (w := weight x) (k := k) (a := 1) (b := 1)
      (hh 0 (by omega)) (fun j hj => hh (j + 1) (by omega))
    unfold copies
    omega

/-- With positive gaps, zero circulation forces at least two terms per edge. -/
theorem zeroFluxBound {n : Nat} {gap : Nat → Nat} {x : Counts}
    (hg : ∀ i, i < n → 0 < gap i) (hb : Blocks n x)
    (hn : Neutral n gap x) (hz : flux gap x 0 = 0) : 2 * n ≤ copies n x := by
  have two : ∀ i, i < n → 2 ≤ weight x i := by
    intro i hi
    have he := (constantFlux hn i hi).trans hz
    have hp := hg i hi
    have hw := allOccupied hb i hi
    unfold weight at hw ⊢
    unfold flux at he
    have hc := (Int.mul_eq_zero.mp he).resolve_left (by omega)
    omega
  cases n with
  | zero => omega
  | succ k =>
    have ht := totalBound (w := weight x) (k := k) (a := 2) (b := 2)
      (two 0 (by omega)) (fun j hj => two (j + 1) (by omega))
    unfold copies
    omega

def special (g i : Nat) := if i = 0 then g else 1

def threshold (n g : Nat) := min (2 * n) (1 + (n - 1) * g)

/-- A nonzero flux has magnitude at least g. Each ordinary edge must
carry that many singly charged modes, in addition to the exceptional edge. -/
theorem nonzeroFluxBound {n g : Nat} {x : Counts} (hb : Blocks n x)
    (hn : Neutral n (special g) x) (hz : flux (special g) x 0 ≠ 0) :
    1 + (n - 1) * g ≤ copies n x := by
  have ha : g ≤ (flux (special g) x 0).natAbs := by
    simp only [flux, special, Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.le_mul_of_pos_right
    apply Int.natAbs_pos.mpr
    intro he
    exact hz (by simp [flux, he])
  have hg : ∀ i, i + 1 < n → g ≤ weight x (i + 1) := by
    intro i hi
    rw [← constantFlux hn (i + 1) hi] at ha
    simp [flux, special] at ha
    have hi' := Int.natAbs_sub_le (x.pos (i + 1) : Int) (x.neg (i + 1) : Int)
    simp only [Int.natAbs_natCast] at hi'
    exact Nat.le_trans ha hi'
  cases n with
  | zero => obtain ⟨⟨i, hi, _⟩, _⟩ := hb; omega
  | succ k =>
    have ht := totalBound (w := weight x) (k := k) (a := 1) (b := g)
      (allOccupied hb 0 (by omega)) (fun i hi => hg i (by omega))
    exact Nat.le_trans ht (Nat.le_add_right _ _)

theorem thresholdBound {n g : Nat} {x : Counts} (hg : 0 < g)
    (hb : Blocks n x) (hn : Neutral n (special g) x) :
    threshold n g ≤ copies n x := by
  by_cases hz : flux (special g) x 0 = 0
  · exact Nat.le_trans (Nat.min_le_left _ _)
      (zeroFluxBound (fun i _ => by unfold special; split <;> omega) hb hn hz)
  · exact Nat.le_trans (Nat.min_le_right _ _) (nonzeroFluxBound hb hn hz)

/-- A balanced pair of opposite signs on every link always suffices. -/
def doubled : Counts := ⟨fun _ => 1, fun _ => 1, 0⟩

theorem doubledAttains (n : Nat) (hn : 0 < n) (gap : Nat → Nat) :
    Blocks n doubled ∧ Neutral n gap doubled ∧ copies n doubled = 2 * n := by
  refine ⟨⟨⟨0, hn, by decide⟩, fun _ _ _ => by simp [weight, doubled]⟩,
    fun i _ => by simp [flux, doubled], ?_⟩
  cases n with
  | zero => omega
  | succ k =>
    unfold copies
    rw [totalFormula (a := 2) (b := 2) rfl (fun _ _ => rfl)]
    simp [doubled]
    omega

/-- One positive sign on the exceptional link and g on all others. -/
def winding (g : Nat) : Counts := ⟨fun i => if i = 0 then 1 else g, fun _ => 0, 0⟩

theorem windingAttains (n g : Nat) (hn : 0 < n) (hg : 0 < g) :
    Blocks n (winding g) ∧ Neutral n (special g) (winding g) ∧
    copies n (winding g) = 1 + (n - 1) * g := by
  have hw : ∀ i, 0 < weight (winding g) i := by
    intro i
    simp [weight, winding]
    split <;> omega
  have hf : ∀ i, flux (special g) (winding g) i = (g : Int) := by
    intro i
    by_cases hi : i = 0 <;> simp [flux, special, winding, hi]
  refine ⟨⟨⟨0, hn, hw _⟩, fun _ _ _ => hw _⟩, fun i _ => (hf i).trans (hf _).symm, ?_⟩
  cases n with
  | zero => omega
  | succ k =>
    unfold copies
    rw [totalFormula (a := 1) (b := g) rfl (fun _ _ => by simp [weight, winding])]
    simp [winding]

/-- Exact minimum for any positive integer exceptional gap. -/
theorem exactMinimum (n g : Nat) (hn : 0 < n) (hg : 0 < g) :
    (∀ x, Blocks n x → Neutral n (special g) x → threshold n g ≤ copies n x) ∧
    ∃ x, Blocks n x ∧ Neutral n (special g) x ∧ copies n x = threshold n g := by
  refine ⟨fun _ => thresholdBound hg, ?_⟩
  rw [threshold, Nat.min_def]
  split
  · exact ⟨doubled, doubledAttains _ hn _⟩
  · exact ⟨winding g, windingAttains _ _ hn hg⟩

theorem threeIsSharp (n : Nat) (hn : 2 ≤ n) :
    (∀ x, Blocks n x → Neutral n (special 3) x → 2 * n ≤ copies n x) ∧
    ∃ x, Blocks n x ∧ Neutral n (special 3) x ∧ copies n x = 2 * n := by
  have he := exactMinimum n 3 (by omega) (by decide)
  have hc : threshold n 3 = 2 * n := by
    rw [threshold, Nat.min_def, if_pos (by omega)]
  rwa [hc] at he

/-! ## Arbitrary lists of positive integer gaps -/

def period (gap : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (period gap n).lcm (gap n)

theorem periodPositive {gap : Nat → Nat} {n : Nat}
    (hg : ∀ i, i < n → 0 < gap i) : 0 < period gap n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    exact Nat.lcm_pos (ih (fun i hi => hg i (by omega))) (hg n (by omega))

theorem dividesPeriod {gap : Nat → Nat} {n i : Nat} (hi : i < n) :
    gap i ∣ period gap n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem periodDivides {gap : Nat → Nat} {n c : Nat}
    (h : ∀ i, i < n → gap i ∣ c) : period gap n ∣ c := by
  induction n with
  | zero => exact Nat.one_dvd _
  | succ n ih =>
    exact Nat.lcm_dvd (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- The minimum cost of a nonzero circulation. -/
def windingCost (gap : Nat → Nat) (n : Nat) :=
  total (fun i => period gap n / gap i) n

def firstFailure (gap : Nat → Nat) (n : Nat) := min (2 * n) (windingCost gap n)

theorem totalMono {u v : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → u i ≤ v i) : total u n ≤ total v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem windingBound {n : Nat} {gap : Nat → Nat} {x : Counts}
    (hn : Neutral n gap x) (hz : flux gap x 0 ≠ 0) :
    windingCost gap n ≤ copies n x := by
  have hf : ∀ i, i < n → (flux gap x 0).natAbs =
      gap i * ((x.pos i : Int) - (x.neg i : Int)).natAbs := by
    intro i hi
    rw [← constantFlux hn i hi, flux, Int.natAbs_mul, Int.natAbs_natCast]
  have hd : period gap n ∣ (flux gap x 0).natAbs := by
    apply periodDivides
    intro i hi
    rw [hf i hi]
    exact Nat.dvd_mul_right _ _
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd
  refine Nat.le_trans (totalMono ?_) (Nat.le_add_right _ _)
  intro i hi
  apply Nat.div_le_of_le_mul
  rw [hf i hi] at hl
  refine Nat.le_trans hl (Nat.mul_le_mul_left _ ?_)
  simpa [weight] using Int.natAbs_sub_le (x.pos i : Int) (x.neg i : Int)

/-- Realize the smallest positive circulation with no canceling pairs. -/
def minimalWinding (gap : Nat → Nat) (n : Nat) : Counts :=
  ⟨fun i => period gap n / gap i, fun _ => 0, 0⟩

theorem windingCostAttained {n : Nat} {gap : Nat → Nat} (hn : 0 < n)
    (hg : ∀ i, i < n → 0 < gap i) :
    Blocks n (minimalWinding gap n) ∧ Neutral n gap (minimalWinding gap n) ∧
    copies n (minimalWinding gap n) = windingCost gap n := by
  have hnxt : ∀ i, nextPort n i < n := by
    intro i
    unfold nextPort
    split <;> omega
  have hw : ∀ i, i < n → 0 < weight (minimalWinding gap n) i := by
    intro i hi
    exact Nat.div_pos (Nat.le_of_dvd (periodPositive hg) (dividesPeriod hi)) (hg i hi)
  have hf : ∀ i, i < n → flux gap (minimalWinding gap n) i = (period gap n : Int) := by
    intro i hi
    simpa [flux, minimalWinding, Int.natCast_mul] using
      congrArg (fun a : Nat => (a : Int)) (Nat.mul_div_cancel' (dividesPeriod (gap := gap) hi))
  exact ⟨⟨⟨0, hn, hw _ hn⟩, fun i _ _ => hw _ (hnxt i)⟩,
    fun i hi => (hf i hi).trans (hf _ (hnxt i)).symm, rfl⟩

/-- The threshold theorem for arbitrary positive integer gaps.
A neutral blocking product exists at exactly k copies iff
k ≥ min(2n, ∑ᵢ lcm(gap) / gapᵢ). Identity factors fill surplus slots. -/
theorem exactAtCopies {n : Nat} {gap : Nat → Nat} (hn : 0 < n)
    (hg : ∀ i, i < n → 0 < gap i) (k : Nat) :
    (∃ x, Blocks n x ∧ Neutral n gap x ∧ copies n x = k) ↔ firstFailure gap n ≤ k := by
  constructor
  · rintro ⟨x, hb, hq, rfl⟩
    by_cases hz : flux gap x 0 = 0
    · exact Nat.le_trans (Nat.min_le_left _ _) (zeroFluxBound hg hb hq hz)
    · exact Nat.le_trans (Nat.min_le_right _ _) (windingBound hq hz)
  · intro hk
    have hm : ∃ x, Blocks n x ∧ Neutral n gap x ∧ copies n x = firstFailure gap n := by
      rw [firstFailure, Nat.min_def]
      split
      · exact ⟨doubled, doubledAttains _ hn _⟩
      · exact ⟨minimalWinding gap n, windingCostAttained hn hg⟩
    obtain ⟨x, hb, hq, he⟩ := hm
    refine ⟨{ x with scalars := k - total (weight x) n }, hb, hq, ?_⟩
    change total (weight x) n + (k - total (weight x) n) = k
    unfold copies at he
    omega

/-! ## Identical unit gaps with two three-port terms

For n ≥ 3, sources 0 and 1 each carry charge −2 on their own input/output
jointly and send +1 to each of the other two inputs among {0,1,2}.
Each remaining source i carries −1 and sends +1 to i+1 modulo n.
All terms also occur with conjugate signs. Every source still sends
to its successor, so the predicate Blocks is equivalent to coverage:
successor coverage forces all edges present, which covers all extra inputs.
-/

def imbalance (x : Counts) (i : Nat) : Int := (x.pos i : Int) - (x.neg i : Int)

/-- The four groups of local conservation equations, at ports 0, 1,
2, and the remaining ports. -/
def resonantNeutral (n : Nat) (x : Counts) : Prop :=
  2 * imbalance x 0 = imbalance x 1 + imbalance x (n - 1) ∧
  2 * imbalance x 1 = imbalance x 0 ∧
  imbalance x 2 = imbalance x 0 + imbalance x 1 ∧
  ∀ i, 2 ≤ i → i + 1 < n → imbalance x (i + 1) = imbalance x i

theorem resonantFlow {n : Nat} {x : Counts} (h : resonantNeutral n x) :
    imbalance x 0 = 2 * imbalance x 1 ∧
    ∀ i, 2 ≤ i → i < n → imbalance x i = 3 * imbalance x 1 := by
  obtain ⟨_, h1, h2, ht⟩ := h
  refine ⟨h1.symm, ?_⟩
  intro i
  induction i with
  | zero => omega
  | succ j ih =>
    intro hj hn
    by_cases h : j = 1
    · subst j
      change imbalance x 2 = _
      omega
    · have he := ht j (by omega) hn
      exact he.trans (ih (by omega) (by omega))

theorem resonantBound {n : Nat} {x : Counts} (hn : 3 ≤ n)
    (hb : Blocks n x) (hq : resonantNeutral n x) : 2 * n ≤ copies n x := by
  obtain ⟨h0, hr⟩ := resonantFlow hq
  by_cases hz : imbalance x 1 = 0
  · have h : ∀ i, i < n → imbalance x i = 0 := by
      intro i hi
      by_cases he : i = 0
      · subst i; omega
      by_cases ho : i = 1
      · subst i; exact hz
      have ht := hr i (by omega) hi
      omega
    have hp : Neutral n (fun _ => 1) x := by
      intro i hi
      have hs : nextPort n i < n := by unfold nextPort; split <;> omega
      change 1 * imbalance x i = 1 * imbalance x (nextPort n i)
      rw [h i hi, h _ hs]
    exact zeroFluxBound (fun _ _ => by decide) hb hp
      (by change 1 * imbalance x 0 = 0; rw [h 0 (by omega)]; decide)
  · have left : 2 ≤ weight x 0 := by
      unfold weight
      unfold imbalance at h0 hz
      omega
    have mid : 1 ≤ weight x 1 := allOccupied hb _ (by omega)
    have right : ∀ i, 2 ≤ i → i < n → 3 ≤ weight x i := by
      intro i hi hn'
      have hh := hr i hi hn'
      unfold weight
      unfold imbalance at hh hz
      omega
    have cost : ∀ k, k + 2 ≤ n → 3 + 3 * k ≤ total (weight x) (k + 2) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [total]
        omega
      | succ j ih =>
        intro hj
        have hh := ih (by omega)
        have hu := right (j + 2) (by omega) (by omega)
        change _ ≤ total (weight x) (j + 2) + weight x (j + 2)
        omega
    have hc := cost (n - 2) (by omega)
    rw [show n - 2 + 2 = n by omega] at hc
    unfold copies
    omega

/-- Identical resonant qubits attain the upper bound for n ≥ 3
with three-port supports. -/
theorem resonantMinimum (n : Nat) (hn : 3 ≤ n) :
    (∀ x, Blocks n x → resonantNeutral n x → 2 * n ≤ copies n x) ∧
    ∃ x, Blocks n x ∧ resonantNeutral n x ∧ copies n x = 2 * n := by
  obtain ⟨hb, _, hc⟩ := doubledAttains n (by omega) (fun _ => 1)
  exact ⟨fun _ => resonantBound hn, doubled, hb,
    by simp [resonantNeutral, imbalance, doubled], hc⟩

end GapRing
