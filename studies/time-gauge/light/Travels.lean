import Allwaves
import Overtones

/- **In a state that never changes there is light that moves.** `Allwaves` compares one clock with many others at once. Here the clocks are the waves of a field whose frequencies are whole multiples of one frequency, for example light that goes round in a ring or back and forth between two mirrors. Every state of such a field that never changes and has enough quanta is a mixture of histories. In each of them the light has a fixed shape, and this shape moves with a constant speed. If the energy is large, this is so for nearly all states that never change. -/
namespace Travels
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Allwaves Frequent Overtones ContinuousLinearMap

section shape
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} {b : ι → V →L[ℂ] V} {m : ι → ℕ}

/-- **The field at the place `y`.** The waves run round a ring in one direction, and `y` is an angle on this ring. The wave `i` has `m i` crests on the ring. Its hand is `b i`, and it is taken with the strength `c i`. -/
noncomputable def strength (b : ι → V →L[ℂ] V) (m : ι → ℕ) (c : ι → ℂ) (s : Finset ι) (y : ℝ) : V →L[ℂ] V := ∑ i ∈ s, (c i * turn (m i * y)) • b i

/-- A shape on the ring: every wave with its strength `c i`, moved by its own answer `w i`. -/
noncomputable def shape (m : ι → ℕ) (c w : ι → ℂ) (s : Finset ι) (y : ℝ) : ℂ := ∑ i ∈ s, c i * w i * turn (m i * y)

/-- **A fixed shape that moves with a constant speed.** Let the hands of the waves show the time `t` in the state `ψ`, up to `δ i`. This is what `Allwaves.Chorus` says of every history in the mixture. Then the mean field at the place `y` and the time `t` is the shape at the place `y + ω t`. So the whole shape goes round the ring with the speed `- ω` and does not change. -/
theorem moves {ψ : V} (one : ‖ψ‖ = 1) {c w : ι → ℂ} {δ : ι → ℝ} {s : Finset ι} {ω t : ℝ} (shows : ∀ i ∈ s, ‖b i ψ - (w i * turn (m i * ω * t)) • ψ‖ ≤ δ i) (y : ℝ) : ‖⟪ψ, strength b m c s y ψ⟫_ℂ - shape m c w s (y + ω * t)‖ ≤ ∑ i ∈ s, ‖c i‖ * δ i := by
  rw [strength, ContinuousLinearMap.sum_apply, inner_sum, shape, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun i hi => ?_
  have e : ⟪ψ, ((c i * turn (m i * y)) • b i) ψ⟫_ℂ - c i * w i * turn (m i * (y + ω * t)) = c i * turn (m i * y) * ⟪ψ, b i ψ - (w i * turn (m i * ω * t)) • ψ⟫_ℂ := by
    have n : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, one]; simp
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_sub_right, inner_smul_right, n, show (m i : ℝ) * (y + ω * t) = m i * ω * t + m i * y by ring, turn_add]
    ring
  rw [e, norm_mul, norm_mul, turn_norm, mul_one]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [one, one_mul]
  exact shows i hi

end shape

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {ι : Type*} {e : ι → κ} {o : κ} {m : ι → ℕ}

theorem hand_take (k : κ) : hand (W := W) k = take (Finsupp.single k 1) := swap_none _

omit [Countable κ] in
theorem lone {j k : κ} (jk : j ≠ k) (r r' : ℕ) : Alien (Finsupp.single j r) (Finsupp.single k r') := fun i => by
  by_cases h : j = i
  · right; subst h; exact Finsupp.single_eq_of_ne jk
  · left; exact Finsupp.single_eq_of_ne (Ne.symm h)

theorem take_full (p : κ →₀ ℕ) : take (W := W) p * adjoint (take p) = 1 := lower_full _

theorem take_small (p : κ →₀ ℕ) (v : Field κ W) : ‖take p v‖ ≤ ‖v‖ := by
  have := swap_norm (W := W) 0 p v
  rw [swap_none] at this
  have c := chance_not {n | p ≤ n} v
  have n : 0 ≤ chance {n | p ≤ n}ᶜ v := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **The waves of a field are clocks of this kind.** The wave `o` has the frequency `f o`, and each wave `e i` has `m i` times this frequency. The rest of the universe can be anything. -/
theorem choir (R : ℝ → W ≃ₗᵢ[ℂ] W) (away : ∀ i, e i ≠ o) (some : ∀ i, m i ≠ 0) (tuned : ∀ i, f (e i) = m i * f o) (runs : f o ≠ 0) : Choir (law (W := W) f R) (hand o) (fun i => hand (e i)) m (-f o) where
  full := by rw [hand_take]; exact take_full _
  short := swap_small _ _
  small i := swap_small _ _
  apart i := by rw [hand_take, hand_take]; exact (take_com _ _).eq
  free i := by rw [hand_take, hand_take]; exact (put_take (lone (away i).symm 1 1)).eq
  others i j := by rw [hand_take, hand_take]; exact (take_com _ _).eq
  first t v := by
    have := take_ticks (w := f) (W := W) R (Finsupp.single o 1) t v
    rw [energy_one, Nat.cast_one, one_mul] at this
    rwa [hand_take]
  second i t v := by
    have := take_ticks (w := f) (W := W) R (Finsupp.single (e i) 1) t v
    rw [energy_one, Nat.cast_one, one_mul, tuned i, neg_mul_eq_mul_neg] at this
    rwa [hand_take]
  some := some
  runs := neg_ne_zero.mpr runs

theorem hand_pow (k : κ) (n : ℕ) : hand (W := W) k ^ n = take (Finsupp.single k n) := by
  rw [hand, swap_pow (fun i => Or.inl rfl), smul_zero, swap_none, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem lead_swap (i : ι) : lead (hand (W := W) o) (fun i => hand (e i)) m i = swap (Finsupp.single o (m i)) (Finsupp.single (e i) 1) := by
  rw [lead, ahead, hand_pow, hand_take, swap]

/-- The quanta that are needed: `n` in the wave `o` and `L` in each of the waves `e i` with `i` in `s`. -/
noncomputable def needs (o : κ) (e : ι → κ) (s : Finset ι) (n L : ℕ) : κ →₀ ℕ := Finsupp.single o n + ∑ i ∈ s, Finsupp.single (e i) L

/-- What the steps of the differences do to the field. -/
theorem word_swap [DecidableEq ι] (away : ∀ i, e i ≠ o) {L : ℕ} {s : Finset ι} {Y : Field κ W →L[ℂ] Field κ W} (hY : Word (lead (hand o) (fun i => hand (e i)) m) L s Y) :
    ∃ (c : ℕ) (q : κ →₀ ℕ), q ≤ ∑ i ∈ s, Finsupp.single (e i) L ∧ Y = swap (Finsupp.single o c) q := by
  induction hY with
  | none => exact ⟨0, 0, le_rfl, by rw [Finsupp.single_zero, swap_none]; exact (ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl)⟩
  | @more s i l Y hi hl _ ih =>
    obtain ⟨c, q, hq, rfl⟩ := ih
    refine ⟨l * m i + c, Finsupp.single (e i) l + q, ?_, ?_⟩
    · rw [Finset.sum_insert hi]
      exact add_le_add (Finsupp.single_le_single.mpr hl.le) hq
    · rw [lead_swap, swap_pow (lone (away i).symm _ _), swap_mul, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, Finsupp.single_add]
      rw [Finsupp.smul_single]
      exact lone (away i) _ _

/-- If there are enough quanta, the steps of the differences always find something. -/
theorem plenty [DecidableEq ι] (away : ∀ i, e i ≠ o) {L : ℕ} {s : Finset ι} {Y : Field κ W →L[ℂ] Field κ W} (hY : Word (lead (hand o) (fun i => hand (e i)) m) L s Y) (n : ℕ) (Φ : Field κ W) : ‖take (needs o e s n L) Φ‖ ≤ ‖(hand o ^ n) (Y Φ)‖ := by
  obtain ⟨c, q, hq, rfl⟩ := word_swap away hY
  have a : take (Finsupp.single o c) ((hand o ^ n) (swap (Finsupp.single o c) q Φ)) = take (Finsupp.single o n + q) Φ := by
    rw [hand_pow, swap, ← take_add, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (take (Finsupp.single o c)), (take_com _ _).eq, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (take (Finsupp.single o c)), take_full, ContinuousLinearMap.one_apply]
  refine le_trans ?_ (take_small (Finsupp.single o c) _)
  have b : needs o e s n L = (∑ i ∈ s, Finsupp.single (e i) L - q) + (Finsupp.single o n + q) := by
    rw [add_left_comm, tsub_add_cancel_of_le hq, needs]
  rw [a, b, ← take_add]
  exact take_small _ _

/-- **Every state of a field that never changes and has enough quanta is a mixture of histories in which all its waves go on together.** The waves `e i` with `i` in `s` have whole multiples `m i` of the frequency of the wave `o`. The rest of the universe can be anything with any law. Except with a chance of at most `x ^ 4`, let there be `K - 1` quanta in the wave `o` and `L` in each of the others, with `L ≥ 4 n K ^ 2 / x ^ 3` for `n` other waves. Then `Φ` is a mixture of histories in the sense of `Allwaves.Chorus`. -/
theorem together {T : ℝ} [Fact (0 < T)] [DecidableEq ι] (R : ℝ → W ≃ₗᵢ[ℂ] W) (away : ∀ i, e i ≠ o) (some : ∀ i, m i ≠ 0) (tuned : ∀ i, f (e i) = m i * f o) (runs : f o ≠ 0) (s : Finset ι) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, law f R t Φ = p • Φ) (round : ∃ z : ℤ, -f o * T = 2 * Real.pi * z) {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 4 * s.card * K ^ 2 / x ^ 3 ≤ L)
    (quanta : 1 - x ^ 4 ≤ ‖take (needs o e s (K - 1) L) Φ‖ ^ 2) : Chorus (law f R) (hand o) (fun i => hand (e i)) m s T (-f o) Φ K x :=
  (choir R away some tuned runs).all s one rest round hK hL x0 x1 many fun _ hY => quanta.trans (pow_le_pow_left₀ (norm_nonneg _) (plenty away hY _ _) 2)

omit [Countable κ] in
theorem needs_energy (tuned : ∀ i, f (e i) = m i * f o) (s : Finset ι) (n L : ℕ) : energy f (needs o e s n L) = (n + L * ∑ i ∈ s, m i : ℕ) * f o := by
  classical
  rw [needs, energy_add, energy_one]
  have : energy f (∑ i ∈ s, Finsupp.single (e i) L) = (L * ∑ i ∈ s, m i : ℕ) * f o := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul]; exact Finsupp.sum_zero_index
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, energy_add, ih, energy_one, tuned]; push_cast; ring
  rw [this]
  push_cast
  ring

/-- **Nearly every state that never changes has moving light in it.** Look at all states of length one with the energy `E`. The share of them that are not mixtures of histories in which all the waves go on together is at most `(1 - r) / x ^ 4`. Here `r` is the number of independent states with the energy `E` less the energy of the quanta that are needed, divided by the number of states with the energy `E`. -/
theorem nearly_every {T : ℝ} [Fact (0 < T)] [DecidableEq ι] (R : ℝ → W ≃ₗᵢ[ℂ] W) (away : ∀ i, e i ≠ o) (some : ∀ i, m i ≠ 0) (tuned : ∀ i, f (e i) = m i * f o) (runs : f o ≠ 0) (s : Finset ι) {E : ℝ} [FiniteDimensional ℂ (shell (law (W := W) f R) E)] {Ψ : shell (law (W := W) f R) E} (one : ‖Ψ‖ = 1) (round : ∃ z : ℤ, -f o * T = 2 * Real.pi * z) {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 4 * s.card * K ^ 2 / x ^ 3 ≤ L) :
    share Ψ (fun v => ¬ Chorus (law (W := W) f R) (hand o) (fun i => hand (e i)) m s T (-f o) v K x) ≤ (1 - states (law (W := W) f R) (E - (K - 1 + L * ∑ i ∈ s, m i : ℕ) * f o) / states (law (W := W) f R) E) / x ^ 4 := by
  have n := nearly_all (c := take (W := W) (needs o e s (K - 1) L)) (ω := -energy f (needs o e s (K - 1) L)) (lower_small _) (lower_full _) (take_ticks R _) one (pow_pos x0 4) (P := fun v => Chorus (law (W := W) f R) (hand o) (fun i => hand (e i)) m s T (-f o) v K x) fun v hv v1 hh =>
    together R away some tuned runs s v1 (fun t => ⟨_, hv t⟩) round hK hL x0 x1 many hh
  rwa [needs_energy tuned, ← sub_eq_add_neg] at n

end field

section mirrors
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} {o : κ}

/-- **Light between two mirrors moves in nearly every state that never changes.** There are finitely many waves. Their frequencies are whole multiples of the lowest one, `u`, and at most `M u`. There is nothing else in the universe. `S` is the sum of the frequencies of all waves but the lowest wave `o`, in units of `u`. Look at all states of length one with the energy `(N + K - 1 + L S) u`. None of them ever changes. The share of them that are not mixtures of histories in which all the waves go on together goes to zero if `N` goes up. -/
theorem mirrors {T : ℝ} [Fact (0 < T)] (some : ∀ i, 1 ≤ m i) {M : ℕ} (most : ∀ i, m i ≤ M) (ho : m o = 1) {u : ℝ} (u0 : u ≠ 0) {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 4 * (Fintype.card {i // i ≠ o}) * K ^ 2 / x ^ 3 ≤ L) (round : ∃ z : ℤ, -u * T = 2 * Real.pi * z) (N : ℕ) (other : 2 ≤ Fintype.card κ)
    [FiniteDimensional ℂ (shell (alone fun i => m i * u) ((N + (K - 1 + L * ∑ i : {i // i ≠ o}, m i) : ℕ) * u))] {Ψ : shell (alone fun i => m i * u) ((N + (K - 1 + L * ∑ i : {i // i ≠ o}, m i) : ℕ) * u)} (one : ‖Ψ‖ = 1) :
    share Ψ (fun v => ¬ Chorus (alone fun i => m i * u) (hand o) (fun i : {i // i ≠ o} => hand (i : κ)) (fun i => m i) Finset.univ T (-u) v K x) ≤
      (K - 1 + L * ∑ i : {i // i ≠ o}, m i : ℕ) * (M * (Fintype.card κ - 1 : ℕ)) / ((N + M * (Fintype.card κ - 1 : ℕ)) * x ^ 4) := by
  have A0 : (0 : ℝ) < (fits m (N + (K - 1 + L * ∑ i : {i // i ≠ o}, m i))).card := by
    have n0 : Ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero)
    haveI : Nontrivial (shell (alone fun i => m i * u) ((N + (K - 1 + L * ∑ i : {i // i ≠ o}, m i) : ℕ) * u)) := ⟨Ψ, 0, n0⟩
    rw [← (number some u0 (N + (K - 1 + L * ∑ i : {i // i ≠ o}, m i))).2, states]
    exact_mod_cast Module.finrank_pos
  have fo : (fun i => m i * u : κ → ℝ) o = u := by simp [ho]
  have c := nearly_every (W := ℂ) (f := fun i => m i * u) (e := fun i : {i // i ≠ o} => (i : κ)) (o := o) (m := fun i : {i // i ≠ o} => m i) (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (fun i => i.2) (fun i => Nat.one_le_iff_ne_zero.mp (some i)) (fun i => by rw [fo]) (by rw [fo]; exact u0) Finset.univ one (by rw [fo]; exact round) hK hL x0 x1 (by rwa [Finset.card_univ])
  rw [fo] at c
  set J := K - 1 + L * ∑ i : {i // i ≠ o}, m i
  have down : ((N + J : ℕ) : ℝ) * u - (J : ℕ) * u = N * u := by push_cast; ring
  rw [down, (number some u0 N).2, (number some u0 (N + J)).2] at c
  refine c.trans (rare_bound some ho most x0 N J other A0)

end mirrors

#print axioms moves
#print axioms hand_take
#print axioms lone
#print axioms take_full
#print axioms take_small
#print axioms choir
#print axioms hand_pow
#print axioms lead_swap
#print axioms word_swap
#print axioms plenty
#print axioms together
#print axioms needs_energy
#print axioms nearly_every
#print axioms mirrors
end Travels
