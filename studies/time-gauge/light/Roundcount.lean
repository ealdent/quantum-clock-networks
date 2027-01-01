import Strongcells
import Zerosum

/- **A clock with two hands in a state that never changes.** Two waves of true light have the frequencies `f₀` and `q f₀`. Both are asked with exclusive answers. The fast wave tells the time within its round, and the slow wave tells in which of the `q` rounds of the fast wave it is. There are solutions of the equation without time in which this clock is as exact and as fine as one likes, and in which the matter in different rounds is in different states (`round_clock`). The same holds in a universe that has a size with negative energy and no energy as a whole (`round_universe`), and for an atom with two levels (`round_atom`). -/
namespace Roundcount
open ContinuousLinearMap Cells Cellrest Goodcuts Cutpoints
open Waveclocks (energy)
open Asklight (acts)
open Onedipole (Apart)
open Newround Twohands Handclock Strongcells

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Light and matter with one exact energy**, for several waves. `energy f n` is the energy of the light with `n k` quanta in the wave `k`, and `acts` is the whole energy between light and matter. No number of quanta is cut off. -/
structure Rests {κ : Type*} [Fintype κ] (f : κ → ℝ) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (E : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  rule : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n

/-- **The whole energy is zero**, for several waves. `Ψ m n` belongs to the level `m` of the size, which has the energy `-2 m`, and to `n k` quanta of the wave `k`. The matter has the energy `h + e`. -/
structure Whole {κ : Type*} [Fintype κ] (f : κ → ℝ) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (e : ℝ) (Ψ : ℕ → (κ →₀ ℕ) → W) : Prop where
  one : HasSum (fun p : ℕ × (κ →₀ ℕ) => ‖Ψ p.1 p.2‖ ^ 2) 1
  rule : ∀ m n, ((energy f n : ℝ) : ℂ) • Ψ m n + ((-(2 * m) : ℝ) : ℂ) • Ψ m n + (h (Ψ m n) + (e : ℂ) • Ψ m n) + acts A (Ψ m) n = 0

/-- The size pays for the light of all waves and the matter. -/
theorem size_pays {κ : Type*} [Fintype κ] {f : κ → ℝ} {h : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {E e : ℝ} {Φ : (κ →₀ ℕ) → W} (s : Rests f h A E Φ) {i : ℕ} (fits : e = 2 * i - E) : Whole f h A e fun m => if m = i then Φ else 0 where
  one := by
    have inj : Function.Injective fun n : κ →₀ ℕ => (i, n) := fun a b k => (Prod.ext_iff.mp k).2
    refine (inj.hasSum_iff fun p hp => ?_).mp ?_
    · have : p.1 ≠ i := fun k => hp ⟨p.2, Prod.ext k.symm rfl⟩
      simp [this]
    · simpa [Function.comp_def] using s.one
  rule m n := by
    by_cases k : m = i
    · subst k
      simp only [if_true]
      rw [← s.rule n, fits]
      push_cast
      module
    · simp [k, acts]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- The mean numbers of quanta are finite, and the strength of a single quantum belongs to them. -/
theorem mean_sum {Φ : (Bool →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (k : Bool) (adds : Summable fun n : Bool →₀ ℕ => (n k : ℝ) * ‖Φ n‖ ^ 2) : HasSum (fun n : Bool →₀ ℕ => ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2) (Lightforce.quanta Φ k + 1) :=
  (adds.hasSum.add one).congr_fun fun n => by ring

/-- **The numbers can be chosen.** First comes the number `M`, which bounds the number of marks from below, and then the largest strength of a single quantum. -/
theorem numbers {f₀ P K Z T y₀ δ δ' η : ℝ} (f0 : 0 < f₀) (P0 : 0 < P) (K0 : 0 ≤ K) (Z0 : 0 ≤ Z) (T0 : 0 < T) (y0 : 0 < y₀) (δ0 : 0 < δ) (δ'0 : 0 < δ') (η0 : 0 < η) {q : ℕ} (q0 : 0 < q) :
    ∃ M : ℕ, 0 < M ∧ 1 / (2 * M : ℝ) ≤ δ ∧ 4 * K * (Real.pi / (M * f₀)) ≤ y₀ / (2 * P) ∧ T / M ≤ δ' / 2 ∧ ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ →
      l ^ 2 * (2 * (q * ((M + 1) * M))) ≤ 1 / (64 * f₀) ∧ P ^ 2 * (Z * (l ^ 2 * (q * ((M + 1) * M)) + (T / M + T / M))) ≤ η ^ 2 ∧ l ^ 2 * (256 * (1 / δ + 1)) ≤ 1 := by
  have qp : (0 : ℝ) < q := by exact_mod_cast q0
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ + 4 * K * Real.pi / f₀ * (2 * P) / y₀ + 2 * T / δ' + 4 * (P ^ 2 * Z) * T / η ^ 2)
  have p1 : 0 < 1 / δ := by positivity
  have p2 : 0 ≤ 4 * K * Real.pi / f₀ * (2 * P) / y₀ := by positivity
  have p3 : 0 < 2 * T / δ' := by positivity
  have p4 : 0 ≤ 4 * (P ^ 2 * Z) * T / η ^ 2 := by positivity
  have Mp : (0 : ℝ) < M := by linarith
  have m1 : 1 / δ ≤ M := by linarith
  have m2 : 4 * K * Real.pi / f₀ * (2 * P) ≤ M * y₀ := (div_le_iff₀ y0).mp (by linarith)
  have m3 : T / M ≤ δ' / 2 := by
    have := (div_le_iff₀ δ'0).mp (by linarith : 2 * T / δ' ≤ M)
    rw [div_le_iff₀ Mp]
    linarith
  have m4 : P ^ 2 * Z * (T / M + T / M) ≤ η ^ 2 / 2 := by
    have := (div_le_iff₀ (by positivity : 0 < η ^ 2)).mp (by linarith : 4 * (P ^ 2 * Z) * T / η ^ 2 ≤ M)
    have e : P ^ 2 * Z * (T / M + T / M) = (2 * (P ^ 2 * Z) * T) / M := by field_simp; ring
    rw [e, div_le_iff₀ Mp]
    linarith
  refine ⟨M, by exact_mod_cast Mp, ?_, ?_, m3, ?_⟩
  · rw [div_le_iff₀' δ0] at m1
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity), show 4 * K * (Real.pi / (M * f₀)) * (2 * P) = 4 * K * Real.pi / f₀ * (2 * P) / M by field_simp, div_le_iff₀ Mp]
    linarith
  set Jm : ℝ := q * ((M + 1) * M) with hJm
  have Jm0 : 0 < Jm := by positivity
  set D := 64 * f₀ * (2 * Jm) + Jm * (2 * (P ^ 2 * Z)) / η ^ 2 + 256 * (1 / δ + 1) with hD
  have d1 : 0 < 64 * f₀ * (2 * Jm) := by positivity
  have d2 : 0 ≤ Jm * (2 * (P ^ 2 * Z)) / η ^ 2 := by positivity
  have d3 : 0 < 256 * (1 / δ + 1) := by positivity
  have D0 : 0 < D := by linarith
  refine ⟨√(1 / D), Real.sqrt_pos.mpr (by positivity), fun l l0 le => ?_⟩
  have l2 : 0 < l ^ 2 := by positivity
  have lD : l ^ 2 * D ≤ 1 := by
    have := pow_le_pow_left₀ l0.le le 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ D0] at this
    exact this
  have w1 : l ^ 2 * (64 * f₀ * (2 * Jm)) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) l2.le).trans lD
  have w2 : l ^ 2 * (Jm * (2 * (P ^ 2 * Z)) / η ^ 2) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) l2.le).trans lD
  refine ⟨?_, ?_, (mul_le_mul_of_nonneg_left (by linarith) l2.le).trans lD⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at w2
    linarith

/-- **One given state counts the rounds**, if half of it has many quanta in both waves, the load is at most `T`, and the numbers are chosen as in `numbers`. -/
theorem state_counts {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {f₀ : ℝ} (f0 : 0 < f₀) {q : ℕ} (q0 : 0 < q) {ρ : Bool → ℝ} {y₀ E η δ δ' l T : ℝ} (y0 : 0 < y₀) (l0 : 0 < l)
    (away : ∀ r, 0 < r → r < q → ∀ p ∈ Allowed (2 * |ρ false| * √(1 / (64 * f₀))) (2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀)), ∀ ψ : ℝ → W, Norepeat.Runs h d (two f₀ q p) ψ → (∀ t, ‖ψ t‖ = ‖ψ 0‖) → y₀ * ‖ψ 0‖ ^ 2 ≤ differs f₀ q r ψ)
    {Φ : (Bool →₀ ℕ) → W} (fin : Finite_mean Φ) (plain : ∀ n, ((E - energy (fun k => Twohands.rate q k * f₀) n : ℝ) : ℂ) • Φ n - h (Φ n) = acts (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ n)
    (half : 1 / 2 ≤ ∑ n ∈ Geomcount.range (Geomcount.least (tones f₀ q) (1 / l ^ 2) (8 / (1 / 2))) (Geomcount.most (tones f₀ q) (1 / l ^ 2) (8 / (1 / 2))), ‖Φ n‖ ^ 2) (all : load l Φ Set.univ ≤ T)
    (η0 : 0 < η) (ηa : η ≤ 1 / 24) (ηb : η ≤ δ / 3) (ηc : η ≤ y₀ / (32 * (2 * Real.pi / f₀)) / 6) (δ'0 : 0 < δ') (δa : δ' ≤ δ) (δb : δ' ≤ 1 / 4)
    {M : ℕ} (M0 : 0 < M) (fine : 1 / (2 * M : ℝ) ≤ δ) (short : 4 * (‖h‖ + 2 * (2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀)) * ‖d‖) * (Real.pi / (M * f₀)) ≤ y₀ / (2 * (2 * Real.pi / f₀))) (TM : T / M ≤ δ' / 2)
    (b1 : l ^ 2 * (2 * (q * ((M + 1) * M))) ≤ 1 / (64 * f₀)) (b2 : (2 * Real.pi / f₀) ^ 2 * (32 * (ρ true ^ 2 + ρ false ^ 2) * ‖d‖ ^ 2 * (l ^ 2 * (q * ((M + 1) * M)) + (T / M + T / M))) ≤ η ^ 2) :
    ∃ (i : ℕ) (S : Finset ℕ), 0 < i ∧ 1 / (2 * (q * i) : ℝ) ≤ δ ∧ Counts h d f₀ E q i (fun k => l * ρ k) S Φ δ (y₀ / (32 * (2 * Real.pi / f₀))) := by
  classical
  obtain ⟨i₀, hi₀, g, hg, I, ends, cover⟩ := good_cuts l fin all q0 M0 M0 (half_pos δ'0)
  set i := (M + 1) * (i₀ + 1) with hi
  have i0 : 0 < i := by positivity
  have J0 : 0 < q * i := by positivity
  have iM : M + 1 ≤ i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have iJ : i ≤ q * i := Nat.le_mul_of_pos_left _ q0
  have MJ : (M : ℝ) ≤ (q * i : ℕ) := by exact_mod_cast (by omega : M ≤ q * i)
  have Mp : (0 : ℝ) < M := by exact_mod_cast M0
  have JJ : ((q * i : ℕ) : ℝ) ≤ q * ((M + 1) * M) := by
    have : q * i ≤ q * ((M + 1) * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi₀)
    exact_mod_cast this
  have wide := starts_wide (q * i) g I
  have b1' : l ^ 2 * (2 * (q * i : ℕ)) ≤ 1 / (64 * f₀) := (by gcongr : l ^ 2 * (2 * ((q * i : ℕ) : ℝ)) ≤ l ^ 2 * (2 * (q * ((M + 1) * M)))).trans b1
  set C := (cells Bool (starts (q * i) g I)).filter fun c => ∀ a < 2 * (q * i), waves (fun k => l * ρ k) (q * i) c a ∈ Allowed (2 * |ρ false| * √(1 / (64 * f₀))) (2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀)) with hC
  have often := often_strong wide fin.one (by linarith) half (Finset.filter_subset _ _ : C ⊆ _)
    fun c hc n hn many => Finset.mem_filter.mpr ⟨hc, strong_cell f0 q0 l0 ρ J0 b1' hn many⟩
  refine ⟨i, starts (q * i) g I, i0, ?_, ?_⟩
  · refine le_trans ?_ fine
    rw [Nat.cast_mul] at MJ
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · refine counts self sym f0 q0 i0 y0 away fin.one plain wide (by linarith) (fun z hz => ?_) η0.le b2 (by linarith) (by linarith) (by linarith) ?_ (Finset.filter_subset _ _ : C ⊆ _) (fun c hc => (Finset.mem_filter.mp hc).2) often
    · refine (small_rest J0.ne' wide (edge_ends (lt_of_lt_of_le hg (by omega))) d ρ l fin hz).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left JJ (sq_nonneg l)) ends) (by positivity)
    · refine le_trans ?_ short
      gcongr

/-- The two waves have different frequencies. -/
theorem tones_differ {f₀ : ℝ} (f0 : 0 < f₀) {q : ℕ} (q1 : 1 < q) : ∀ k l, k ≠ l → tones f₀ q k ≠ tones f₀ q l := by
  have qq : (1 : ℝ) < q := by exact_mod_cast q1
  have a : tones f₀ q false ≠ tones f₀ q true := by
    simp only [tones, Twohands.rate, Bool.false_eq_true, if_false, if_true, Nat.cast_one]
    nlinarith
  intro k l kl
  cases k <;> cases l
  · exact absurd rfl kl
  · exact a
  · exact a.symm
  · exact absurd rfl kl

/-- **The clock counts rounds.** The matter has finitely many levels, and no state is left alone both by its energy `h` and by its coupling `d`. A single quantum has the strength `l ρ false` for the slow wave and `l ρ true` for the fast wave, and the slow wave does act on the matter. The fixed number `y` says how different the states of the matter are in different rounds. For every error `δ` and every small enough `l` there are a state with one exact energy, a number of marks and cells, so that `Counts` holds. The marks are closer than the share `δ` of a round. -/
theorem round_clock [FiniteDimensional ℂ W] [Nontrivial W] {f₀ : ℝ} (f0 : 0 < f₀) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) {q : ℕ} (q1 : 1 < q) (ρ : Bool → ℝ) (slow : ρ false ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (Bool →₀ ℕ) → W) (i : ℕ) (S : Finset ℕ), 1 / δ + 1 ≤ E ∧ 0 < i ∧ 1 / (2 * (q * i) : ℝ) ≤ δ ∧
      Rests (fun k => Twohands.rate q k * f₀) h (fun k => ((l * ρ k : ℝ) : ℂ) • d) E Φ ∧ Counts h d f₀ E q i (fun k => l * ρ k) S Φ δ y := by
  have q0 : 0 < q := by omega
  obtain ⟨R, cont, group, hh⟩ := Atomintime.has_law self
  obtain ⟨N, m₀, M₀, l₁, N0, -, -, l10, -, states⟩ := Weaklight.weak_light (fun k => f0.trans_le (tones_ge f0 q0 k)) (tones_differ f0 q1) cont group hh d ρ ⟨false, slow⟩ (ε := 1 / 2) (by norm_num) (by norm_num)
  have a0 : 0 < 2 * |ρ false| * √(1 / (64 * f₀)) := mul_pos (mul_pos two_pos (abs_pos.mpr slow)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨y₀, y0, away⟩ := new_round self sym apart (2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀)) f0 a0 q
  have P0 : 0 < 2 * Real.pi / f₀ := by positivity
  refine ⟨y₀ / (32 * (2 * Real.pi / f₀)), by positivity, fun δ δ0 => ?_⟩
  have δ'0 : 0 < min δ (1 / 4) := lt_min δ0 (by norm_num)
  have η0 : 0 < min (min (1 / 24) (δ / 3)) (y₀ / (32 * (2 * Real.pi / f₀)) / 6) := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  obtain ⟨M, M0, fine, short, TM, l₂, l20, chosen⟩ := numbers f0 P0 (by positivity : 0 ≤ ‖h‖ + 2 * (2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀)) * ‖d‖) (by positivity : 0 ≤ 32 * (ρ true ^ 2 + ρ false ^ 2) * ‖d‖ ^ 2) (by positivity : 0 < 2 * (1 + N)) y0 δ0 δ'0 η0 q0
  refine ⟨min l₁ l₂, lt_min l10 l20, fun l l0 le => ?_⟩
  obtain ⟨E, Φ, low, -, plain, -, shines, steady⟩ := states l l0 (le.trans (min_le_left _ _))
  obtain ⟨b1, b2, b3⟩ := chosen l l0 (le.trans (min_le_right _ _))
  have sums := fun k => mean_sum steady.one k (Forcestates.quanta_adds steady.tame k)
  have fin : Finite_mean Φ := ⟨steady.one, fun k => (sums k).summable⟩
  have all : load l Φ Set.univ ≤ 2 * (1 + N) := by
    have := load_all l fin fun k => (congrArg (l ^ 2 * ·) (sums k).tsum_eq).trans_le (steady.few k)
    rwa [Fintype.card_bool, Nat.cast_ofNat] at this
  have big : 1 / δ + 1 ≤ E := by
    refine le_trans ?_ low
    rw [Fintype.card_bool, show ((1 - 1 / 2) * (1 / 2) / (32 * ((2 : ℕ) : ℝ)) * (1 / l ^ 2) : ℝ) = 1 / (256 * l ^ 2) by field_simp; norm_num, le_div_iff₀ (by positivity)]
    linarith
  have half := shines.many
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at half
  obtain ⟨i, S, i0, thin, c⟩ := state_counts self sym f0 q0 y0 l0 away fin plain half all η0 ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) δ'0 (min_le_left _ _) (min_le_right _ _) M0 fine short TM b1 b2
  exact ⟨E, Φ, i, S, big, i0, thin, ⟨steady.one, plain⟩, c⟩

/-- **The same in a closed universe without energy.** The size has one sharp level `i'` with the energy `-2 i'`, which is at most `-1 / δ`. It cancels the energy `E + e` of light and matter, where `e` is at most one. The whole energy times the state is zero. -/
theorem round_universe [FiniteDimensional ℂ W] [Nontrivial W] {f₀ : ℝ} (f0 : 0 < f₀) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) {q : ℕ} (q1 : 1 < q) (ρ : Bool → ℝ) (slow : ρ false ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e E : ℝ) (i' i : ℕ) (S : Finset ℕ) (Ψ : ℕ → (Bool →₀ ℕ) → W), |e| ≤ 1 ∧ -(2 * i' : ℝ) + (E + e) = 0 ∧ -(2 * i' : ℝ) ≤ -(1 / δ) ∧
      Whole (fun k => Twohands.rate q k * f₀) h (fun k => ((l * ρ k : ℝ) : ℂ) • d) e Ψ ∧ (∀ m ≠ i', Ψ m = 0) ∧ 0 < i ∧ 1 / (2 * (q * i) : ℝ) ≤ δ ∧ Counts h d f₀ E q i (fun k => l * ρ k) S (Ψ i') δ y := by
  obtain ⟨y, y0, all⟩ := round_clock f0 self sym apart q1 ρ slow
  refine ⟨y, y0, fun δ δ0 => ?_⟩
  obtain ⟨l₀, l00, some⟩ := all δ δ0
  refine ⟨l₀, l00, fun l l0 le => ?_⟩
  obtain ⟨E, Φ, i, S, big, i0, fine, s, c⟩ := some l l0 le
  obtain ⟨i', e, fits, small⟩ := Zeroenergy.size_fits (le_trans (by positivity) big : 0 ≤ E)
  have small' := abs_le.mp small
  refine ⟨e, E, i', i, S, fun m => if m = i' then Φ else 0, small, by linarith, by linarith, size_pays s fits, fun m hm => by simp [hm], i0, fine, ?_⟩
  simpa using c

/-- **An atom with two levels in a closed universe without energy.** The levels have the distance `ω`. The atom couples to both waves by its dipole, and a single quantum has the strength `l` for both. -/
theorem round_atom {f₀ ω : ℝ} (f0 : 0 < f₀) (ω0 : ω ≠ 0) {q : ℕ} (q1 : 1 < q) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (e E : ℝ) (i' i : ℕ) (S : Finset ℕ) (Ψ : ℕ → (Bool →₀ ℕ) → Lawstands.Two), |e| ≤ 1 ∧ -(2 * i' : ℝ) + (E + e) = 0 ∧ -(2 * i' : ℝ) ≤ -(1 / δ) ∧
      Whole (fun k => Twohands.rate q k * f₀) ((ω : ℂ) • Movedatom.upper) (fun _ => (l : ℂ) • Inquanta.flip 1) e Ψ ∧ (∀ m ≠ i', Ψ m = 0) ∧ 0 < i ∧ 1 / (2 * (q * i) : ℝ) ≤ δ ∧ Counts ((ω : ℂ) • Movedatom.upper) (Inquanta.flip 1) f₀ E q i (fun _ => l) S (Ψ i') δ y := by
  haveI : FiniteDimensional ℂ Lawstands.Two := Evenatom.two_fin
  haveI : Nontrivial Lawstands.Two := Evenchance.two_more
  simpa only [mul_one] using round_universe f0 (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal]) (Inquanta.flip_sym 1) (Atomintime.atom_apart ω0) q1 (fun _ => 1) one_ne_zero

#print axioms size_pays
#print axioms mean_sum
#print axioms numbers
#print axioms state_counts
#print axioms tones_differ
#print axioms round_clock
#print axioms round_universe
#print axioms round_atom
end Roundcount
