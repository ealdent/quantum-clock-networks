import Oneatom

/- **A universe in one state.** This file puts the pieces together. The universe is closed. It has a size, and it contains light and an atom with two levels that act on each other. All of it has one law that does not depend on time, and one state that obeys the constraint: the law does nothing to it. The state is written down. Its histories are computed, and all errors are as small as one likes (`all_together`). In the histories the universe begins small, grows and shrinks again, the light goes on, and the atom follows the light. -/
namespace Alltogether
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Atomlight Truecounts Strength Populated Onestate Oneatom
open Truelight hiding level
open Friedmann (link step step_at)
open Lawstands (Two level level_inner level_one)

section whole
variable {κ : Type*} [Countable κ] {f : κ → ℝ} {k l : κ}

omit [Countable κ] in
/-- Only the wave `l` acts on the atom. -/
theorem does_only [DecidableEq κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (g : Q →L[ℂ] Q) (l : κ) : does (only_l g l) = only_l (beside g) l := funext fun j => by
  have z : beside (κ := Unit) (0 : Q →L[ℂ] Q) = 0 := ContinuousLinearMap.ext fun x => same fun n => by
    have o := at_smul (0 : ℂ) (0 : Field Unit Q) n
    rw [zero_smul, zero_smul] at o
    rw [beside_at, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, o]
  rw [does, only_l, only_l]
  split_ifs
  · rfl
  · exact z

theorem takes_small (a : ℝ) : ‖beside (κ := Unit) (takes a)‖ ≤ |a| := (beside_norm _).trans (by
  rw [takes, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg a) (step_small _ _))

/-- **The universe of this file.** Its state. `n₀` says how many quanta each wave has at least, `2 M` is the energy that stands against the smallest size level, and `K` is the number of levels that take part. -/
noncomputable def world (k l : κ) (n₀ : κ →₀ ℕ) (M K : ℕ) : Field κ (Field Unit Two) := cosmos (place true) (place false) k l n₀ M K

/-- The energy between atom and light: the atom takes up quanta of the wave `l` and gives them back, with the strength of real light. -/
noncomputable def touch [DecidableEq κ] (k l : κ) (a : ℝ) (N : κ → ℕ) : Field κ (Field Unit Two) →L[ℂ] Field κ (Field Unit Two) := glow (does (only_l (takes a) l)) N {k, l}

/-- The law of light, size and atom if they do nothing to each other. -/
noncomputable def apart (f : κ → ℝ) (l : κ) (e t : ℝ) : Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two) := law f (sizes (beats e (f l))) t

/-- **There is such a law for light, matter and the size of the universe**, for matter of any kind. If the matter alone has the same law at every time, so has the whole. -/
theorem law_exists {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (cont : ∀ q, Continuous fun t => P t q) (group : ∀ s t q, P (s + t) q = P s (P t q)) (f : κ → ℝ) (g : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) :
    ∃ U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q), Evolves (law f (sizes P)) U (fun _ => glow (does g) N s) ∧ ∀ a b v, U (a + b) v = U a (U b v) := by
  have c : ∀ w, Continuous fun t => sizes P t w := Lawstands.field_cont cont
  have r : ∀ a b w, sizes P (a + b) w = sizes P a (sizes P b w) := Lawstands.field_group group
  obtain ⟨U, h, -, steady⟩ := Lawstands.true_law (f := f) c (does g) N s
  exact ⟨U, h, steady r⟩

/-- **The law of this universe exists, and it does the same at every time.** -/
theorem world_law [DecidableEq κ] (f : κ → ℝ) (k l : κ) (a e : ℝ) (N : κ → ℕ) : ∃ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two), Evolves (apart f l e) U (fun _ => touch k l a N) ∧ ∀ s t v, U (s + t) v = U s (U t v) :=
  law_exists (beats_cont e (f l)) (beats_group e (f l)) f _ N _

variable {a e : ℝ} {N : κ → ℕ} {n₀ : κ →₀ ℕ} {M K : ℕ} {U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)}

omit [Countable κ] in
theorem world_one (K0 : K ≠ 0) : ‖world k l n₀ M K‖ = 1 := (stage (M + K) 0 0 0).one M K0

/-- **Its state never changes.** The equation `fits` is the constraint: the energies of light and atom, with what they do to each other, and the energy of the size are together zero. -/
theorem world_still [DecidableEq κ] (kl : k ≠ l) (two : f k = 2) (hU : Evolves (apart f l e) U fun _ => touch k l a N) (fits : energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M) (t : ℝ) : U t (world k l n₀ M K) = world k l n₀ M K := by
  unfold apart touch at hU
  rw [does_only] at hU
  exact (stage (M + K) a e (f l)).still kl two rfl hU fits K t

/-- **A state that never changes has a size that never changes**, whatever the light and the matter are. -/
theorem size_rests {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {V : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {g : κ → Q →L[ℂ] Q} {s : Finset κ} (hV : Evolves (law f (sizes P)) V fun _ => glow (does g) N s) {Φ : Field κ (Field Unit Q)} (rest : ∀ t, V t Φ = Φ) (C : ℕ) : shown (square C) Φ = shown (stay C) Φ := by
  have s := fun t => follows hV C Φ t
  simp only [rest] at s
  have s0 := s 0
  have s1 := s (Real.pi / 2)
  rw [show turn (-2 * 0) = 1 by simp [turn], one_mul] at s0
  rw [show turn (-2 * (Real.pi / 2)) = -1 by rw [show -2 * (Real.pi / 2) = -Real.pi by ring, turn]; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num, neg_one_mul, Complex.neg_re] at s1
  linarith

omit [Countable κ] in
theorem world_stays (K0 : K ≠ 0) : shown (stay (M + K)) (world k l n₀ M K) = 2 * M + K + 1 / 2 := by
  have := (stage (M + K) 0 0 0).size_mean (k := k) (l := l) (n₀ := n₀) K0 le_rfl
  exact (congrArg Complex.re this).trans (Complex.ofReal_re _)

/-- **For the whole state there is no big bang.** The squared size has one mean, and it is the same for ever. -/
theorem world_size [DecidableEq κ] (kl : k ≠ l) (two : f k = 2) (hU : Evolves (apart f l e) U fun _ => touch k l a N) (fits : energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M) (K0 : K ≠ 0) : shown (square (M + K)) (world k l n₀ M K) = 2 * M + K + 1 / 2 :=
  (size_rests hU (world_still kl two hU fits) (M + K)).trans (world_stays K0)

/-- The mean of what a quantity `X` of matter and size shows in the state `v` of the whole. `shown` is its real part. -/
noncomputable def sees {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (X : W →L[ℂ] W) (v : Field κ W) : ℂ := ⟪v, beside X v⟫_ℂ

/-- **What happens in a universe with light, an atom and a size.** The state `Φ` is a mixture of the histories `χ j`. `S` is the squared size. It consists of `D`, which does not swing, and of `A` and its adjoint, which do. `B` is the dipole of the atom. `E` is the mean of the squared size in the state itself, where it never changes. All statements hold for all times `t` from zero to `T` and up to the error `ε`, and the time `t` is the same in all of them. -/
structure Lives {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (k l : κ) (S A D B : W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (Φ : Field κ W) (T E ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) : Prop where
  /-- In each history every wave has a position on its circle at the time zero. -/
  phases : ∀ j i, ‖w j i‖ = 1
  /-- The chances of the histories add up to one. -/
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  /-- Taken together, the histories show at every time what the state shows of size and atom. The numbers of quanta in the light are not compared here. -/
  same : ∀ t, 0 ≤ t → t ≤ T → ∀ X : W →L[ℂ] W, ‖∑ j, sees X (U t (χ j)) - sees X Φ‖ ≤ ε * ‖X‖
  /-- Both waves of the light go on, each at its own frequency. -/
  light : ∀ t, 0 ≤ t → t ≤ T → ∀ i, i = k ∨ i = l → ∑ j, ‖hand i (U t (χ j)) - (w j i * turn (-f i * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  /-- The squared size is its mean times `1 + cos`. It grows from almost nothing, shrinks again to almost nothing, and the wave `k` shows how far this has gone. The mean is the one of this history, times the chance of the history. Only the sum of these numbers over all histories is fixed, it is `E`. -/
  size : ∀ t, 0 ≤ t → t ≤ T → ∑ j, |shown S (U t (χ j)) - shown D (U t (χ j)) * (1 + (w j k * turn (-2 * t)).re)| ≤ ε * E
  /-- In each history the size swings nearly as far as it can. This is what is missing from Friedmann's equation, see `Populated.friedmann`. -/
  full : ∀ t, 0 ≤ t → t ≤ T → ∑ j, √(shown D (U t (χ j)) ^ 2 - reach A (U t (χ j)) ^ 2) ≤ ε * E
  /-- The dipole of the atom turns with the wave `l`, and it is as large as the dipole of an atom can be. -/
  dipoles : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖2 * sees B (U t (χ j)) - w j l * turn (-f l * t) * (‖χ j‖ ^ 2 : ℝ)‖ ≤ ε

/-- The estimates of `Stage.histories` for the numbers of `numbers`. -/
theorem estimates {c ε y ν E M K C : ℝ} (c0 : 0 < c) (c1 : 3 * c ≤ 1) (c2 : 68 * c ≤ ε ^ 2) (e0 : 0 < ε) (M0 : 0 ≤ M) (K1 : 1 ≤ K) (hK : 1 / K ≤ c) (hC : C = M + K) (hE : E = 2 * M + K + 1 / 2) (ν0 : 0 ≤ ν) (y0 : 0 ≤ y) (hν : 2 * ν ≤ c) (hy : y ≤ 2 * c) :
    √(2 * (E + 2 * ν * (2 * C + 3 / 2)) * (2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2))) ≤ √(68 * c) * E ∧ 2 * ν * (2 * C + 3 / 2) ≤ E ∧ √(2 * (1 + 2 * ν) * (0 + 2 * (2 * ν) + 2 * (y * 1) + 2 * ν)) ≤ ε := by
  have E0 : 0 < E := by linarith
  have a1 : 2 * C + 3 / 2 ≤ 3 * E := by linarith
  have a2 : C + 2 ≤ 2 * E := by linarith
  have C0 : 0 ≤ C + 2 := by linarith
  have C0' : 0 ≤ 2 * C + 3 / 2 := by linarith
  have b1 : 2 * ν * (2 * C + 3 / 2) ≤ c * (3 * E) := mul_le_mul hν a1 C0' c0.le
  have b2 : 2 * ν * (C + 2) ≤ c * (2 * E) := mul_le_mul hν a2 C0 c0.le
  have b3 : y * (C + 2) ≤ 2 * c * (2 * E) := mul_le_mul hy a2 C0 (by positivity)
  have b4 : 2 * E / K ≤ 2 * E * c := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have cE : c * E * 3 ≤ E := by nlinarith
  refine ⟨?_, by linarith, ?_⟩
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have s1 : 2 * (E + 2 * ν * (2 * C + 3 / 2)) ≤ 4 * E := by linarith
    have s2 : 2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2) ≤ 17 * c * E := by linarith
    refine (mul_le_mul s1 s2 (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  · refine Real.sqrt_le_iff.mpr ⟨e0.le, ?_⟩
    have s1 : 2 * (1 + 2 * ν) ≤ 4 := by linarith
    have s2 : 0 + 2 * (2 * ν) + 2 * (y * 1) + 2 * ν ≤ 7 * c := by linarith
    refine (mul_le_mul s1 s2 (by positivity) (by positivity)).trans ?_
    linarith

/-- **The histories of such a state**, for everything that is a `Stage`. The numbers `K` and `N₀` depend only on the time `T`, the strength `a` and the error `ε`. -/
theorem lives [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {k l : κ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A D B g : W →L[ℂ] W} {Gu Gl : ℕ → W} {p : W →L[ℂ] W} {e : ℝ} {N : κ → ℕ} {n₀ : κ →₀ ℕ} {M : ℕ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W},
    Stage R Gu Gl p A D B g (M + K) a e (f l) → ‖g‖ ≤ |a| → k ≠ l → f k = 2 → (∀ j, N₀ ≤ N j) → Evolves (law f R) U (fun _ => glow (only_l g l) N {k, l}) → energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), Lives f k l (D + (A + adjoint A)) A D B U (cosmos Gu Gl k l n₀ M K) T (2 * M + K + 1 / 2) ε χ w ∧
      ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive (only_l g l) (fun i => -f i) {k, l} fun i => root (N i) (n₀ i) * w j i)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2 := by
  obtain ⟨c, K, L, N₀, c0, c1, c2, c5, c3, c4, K0, L0, N0, n1, n2, n3, n4, n5⟩ := numbers (T := T) (abs_nonneg a) e0
  refine ⟨K, N₀, K0, fun {W} _ _ _ {f k l R A D B g Gu Gl p e N n₀ M U} h hg kl two big hU fits => ?_⟩
  have N1 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero N0
  have big' : ∀ j, (N₀ : ℝ) ≤ N j := fun j => by exact_mod_cast big j
  have hη : ∀ j, √(1 / (N j : ℝ)) ≤ √(1 / N₀) := fun j => Real.sqrt_le_sqrt (one_div_le_one_div_of_le N1 (big' j))
  have hδ : ∀ j, √((K : ℝ) / N j) ≤ √(K : ℝ) * √(1 / N₀) := fun j => by
    rw [div_eq_mul_one_div, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hη j) (Real.sqrt_nonneg _)
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := h.histories (κ := κ) kl two rfl K0 le_rfl hU fits L0 hη T0 hδ hg rfl rfl rfl rfl
  set ν : ℝ := T * (|a| * (2 * (L * √(1 / N₀)))) with hν
  set y : ℝ := 2 / √(L : ℝ) + 2 * ν with hy
  have ν0 : 0 ≤ ν := by positivity
  have y0 : 0 ≤ y := by positivity
  have y2 : y ≤ 2 * c := by linarith
  obtain ⟨s0, s3, s2⟩ := estimates (K := K) (M := M) (C := ((M + K : ℕ) : ℝ)) (E := 2 * M + K + 1 / 2) c0 c1 c2 e0 (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero K0) n1 (by push_cast; ring) rfl ν0 y0 n3 y2
  have s1 : √(68 * c) * (2 * M + K + 1 / 2) ≤ ε * (2 * M + K + 1 / 2) := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨e0.le, c2⟩) (by positivity)
  have s4 : 4 * √(68 * c) ≤ ε ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (sq_nonneg ε)).2
    have e4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
    rw [mul_pow, Real.sq_sqrt (by positivity), e4]
    linarith
  refine ⟨J, i, χ, w, ⟨w1, sum, fun t t0 tT X => ((all t t0 tT).1 X).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), fun t t0 tT i hi => ((all t t0 tT).2.1 i hi).trans (pow_le_pow_left₀ y0 (by linarith) 2), fun t t0 tT => ((Finset.sum_le_sum fun j _ => as_seen A D (U t (χ j)) _).trans ((all t t0 tT).2.2.2.1)).trans (s0.trans s1), fun t t0 tT => ?_, fun t t0 tT => ((all t t0 tT).2.2.2.2.1).trans s2⟩, fun t t0 tT m hm => ?_⟩
  · refine misses (r := fun j => reach A (U t (χ j))) (d := fun j => ‖2 * ⟪U t (χ j), beside A (U t (χ j))⟫_ℂ - w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖) (fun j => mul_nonneg zero_le_two (norm_nonneg _)) (fun j => lift h.leA (U t (χ j))) (fun j => ?_) (by positivity) e0.le ?_ ((all t t0 tT).2.2.2.1.trans s0) s4
    · have pos : 0 ≤ shown D (U t (χ j)) := (mul_nonneg zero_le_two (norm_nonneg _)).trans (lift h.leA (U t (χ j)))
      have n : ‖w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖ = shown D (U t (χ j)) := by rw [norm_mul, norm_mul, w1, turn_norm, Complex.norm_real, Real.norm_of_nonneg pos, one_mul, one_mul]
      have m : ‖2 * ⟪U t (χ j), beside (κ := κ) A (U t (χ j))⟫_ℂ‖ = reach A (U t (χ j)) := by rw [norm_mul, Complex.norm_ofNat, reach]
      have := norm_sub_norm_le (w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)) (2 * ⟪U t (χ j), beside (κ := κ) A (U t (χ j))⟫_ℂ)
      rwa [n, m, norm_sub_rev] at this
    · have := (abs_le.mp (((all t t0 tT).2.2.1).trans s3)).2
      linarith
  refine ((all t t0 tT).2.2.2.2.2 m hm).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ t0) 2)
  have : 2 * |a| * (y + (√(K : ℝ) * √(1 / N₀) + L * √(1 / N₀) + 2 * ν)) ≤ 2 * |a| * (5 * c) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

omit [Countable κ] in
/-- If the atom obeys Schrödinger's equation in the wave `l`, so does the atom with the size beside it. -/
theorem size_beside [DecidableEq κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P m : ℝ → Q ≃ₗᵢ[ℂ] Q} {g : Q →L[ℂ] Q} {ω : κ → ℝ} {s : Finset κ} {ρ : κ → ℝ} {w : κ → ℂ} (ρ1 : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (w1 : ∀ i, ‖w i‖ = 1) (h : Evolves P m (drive (only_l g l) ω s fun i => ρ i * w i)) : Evolves (sizes P) (sizes m) (drive (only_l (beside g) l) ω s fun i => ρ i * w i) := by
  have := beside_size (fun i => by rw [norm_mul, w1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ1 i).1]; exact (ρ1 i).2) h
  rwa [does_only] at this

/-- **What happens in the universe**, with the size and the atom apart. `P` is the law of the atom alone, `B` is its dipole, `g` is what it does when it takes up a quantum, and `ρ i` is the strength of the wave `i`. The state `Φ` is a mixture of finitely many histories `χ j`, with a position `w j i` of each wave.

* `Lives`: the light goes on, the universe grows from almost nothing and shrinks again, and the dipole of the atom turns with the light. All errors are at most `ε`.
* In each history the mean of the squared size obeys Friedmann's equation `Breathes`. What is missing is the number `q j ^ 2`, which does not change, and all `q j` together are at most `ε E`.
* The atom obeys Schrödinger's equation in the moving wave `l`, up to the error `t ε`. -/
def Happens [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (f : κ → ℝ) (k l : κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (B g : Q →L[ℂ] Q) (ρ : κ → ℝ) (C : ℕ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Φ : Field κ (Field Unit Q)) (T E ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (q : J → ℝ), Lives f k l (square C) (grow C) (stay C) (beside B) U Φ T E ε χ w ∧
    (∑ j, q j ≤ ε * E ∧ ∀ j, 0 ≤ q j ∧ Breathes (fun t => shown (square C) (U t (χ j))) (shown (stay C) (χ j)) (q j ^ 2)) ∧
    ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → Q ≃ₗᵢ[ℂ] Q, (∀ j, Evolves P (m j) (drive (only_l g l) (fun i => -f i) {k, l} fun i => ρ i * w j i)) → ∑ j, ‖U t (χ j) - law f (sizes (m j)) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2

/-- **Friedmann's equation in every state**, with the missing part written as a square. -/
theorem breathes {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {V : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {g : κ → Q →L[ℂ] Q} {s : Finset κ} (hV : Evolves (law f (sizes P)) V fun _ => glow (does g) N s) (C : ℕ) (v : Field κ (Field Unit Q)) : Breathes (fun t => shown (square C) (V t v)) (shown (stay C) v) (√(shown (stay C) v ^ 2 - reach (grow C) v ^ 2) ^ 2) := by
  have le : reach (grow C) v ≤ shown (stay C) v := lift (size_le C) v
  have pos : 0 ≤ shown (stay C) v ^ 2 - reach (grow C) v ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) le 2)
  rw [Real.sq_sqrt pos]
  exact friedmann hV C v

/-- **The histories, with the size and the atom apart**, for matter of any kind that is a `Stage` together with the size. -/
theorem any_atom [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k l : κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {B g : Q →L[ℂ] Q} {Gu Gl : ℕ → Field Unit Q} {p : Field Unit Q →L[ℂ] Field Unit Q} {e : ℝ} {N : κ → ℕ} {n₀ : κ →₀ ℕ} {M : ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)},
    Stage (sizes P) Gu Gl p (grow (M + K)) (stay (M + K)) (beside B) (beside g) (M + K) a e (f l) → ‖beside (κ := Unit) g‖ ≤ |a| → k ≠ l → f k = 2 → (∀ j, N₀ ≤ N j) → Evolves (law f (sizes P)) U (fun _ => glow (does (only_l g l)) N {k, l}) → energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M →
    Happens f k l P B g (fun i => root (N i) (n₀ i)) (M + K) U (cosmos Gu Gl k l n₀ M K) T (2 * M + K + 1 / 2) ε := by
  obtain ⟨K, N₀, K0, all⟩ := lives (κ := κ) a T0 e0
  refine ⟨K, N₀, K0, fun {Q} _ _ _ {f k l P B g Gu Gl p e N n₀ M U} h hg kl two big hU fits => ?_⟩
  have hU' := hU
  rw [does_only] at hU'
  obtain ⟨J, i, χ, w, H, obeys⟩ := all h hg kl two big hU' fits
  have sum : ∑ j, √(shown (stay (M + K)) (χ j) ^ 2 - reach (grow (M + K)) (χ j) ^ 2) ≤ ε * (2 * M + K + 1 / 2) :=
    (Finset.sum_le_sum fun j _ => le_of_eq (by rw [(kept hU (M + K) (χ j) 0).1, (kept hU (M + K) (χ j) 0).2])).trans (H.full 0 le_rfl T0)
  exact ⟨J, i, χ, w, _, H, ⟨sum, fun j => ⟨Real.sqrt_nonneg _, breathes hU (M + K) (χ j)⟩⟩, fun t t0 tT m hm => obeys t t0 tT (fun j => sizes (m j)) fun j => size_beside (fun i => ⟨root_nonneg _ _, root_le_one _ _⟩) (H.phases j) (hm j)⟩

omit [Countable κ] in
/-- **For the whole state the dipole of the atom is zero.** -/
theorem world_dipole [DecidableEq κ] (kl : k ≠ l) : sees (beside dipole) (world k l n₀ M K) = 0 := (stage (M + K) 0 0 0).atom_rests kl M K

/-- **The state of this universe, seen as a whole**, for every law of the kind in question. It never changes, its size is always the same, and the dipole of the atom is zero. -/
theorem world_rests [DecidableEq κ] (kl : k ≠ l) (two : f k = 2) (hU : Evolves (apart f l e) U fun _ => touch k l a N) (fits : energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M) (K0 : K ≠ 0) : ‖world k l n₀ M K‖ = 1 ∧ (∀ t, U t (world k l n₀ M K) = world k l n₀ M K) ∧ shown (square (M + K)) (world k l n₀ M K) = 2 * M + K + 1 / 2 ∧ sees (beside dipole) (world k l n₀ M K) = 0 :=
  ⟨world_one K0, world_still kl two hU fits, world_size kl two hU fits K0, world_dipole kl⟩

end whole

section final
variable {κ : Type*} [Countable κ]

/-- **The histories of this universe**, for every law of the kind in question. -/
theorem world_lives [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ (f : κ → ℝ) {k l : κ}, k ≠ l → f k = 2 → ∀ N : κ → ℕ, (∀ j, N₀ ≤ N j) → ∀ (n₀ : κ →₀ ℕ) (M : ℕ) (e : ℝ), energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M →
    ∀ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two), Evolves (apart f l e) U (fun _ => touch k l a N) →
      Happens f k l (beats e (f l)) dipole (takes a) (fun i => root (N i) (n₀ i)) (M + K) U (world k l n₀ M K) T (2 * M + K + 1 / 2) ε := by
  obtain ⟨K, N₀, K0, all⟩ := any_atom (κ := κ) a T0 e0
  exact ⟨K, N₀, K0, fun f {k l} kl two N big n₀ M e fits U hU => all (stage (M + K) a e (f l)) (takes_small a) kl two big hU fits⟩

/-- **All together.** Space is closed. The universe has a size, and it contains light with any number of waves and an atom with two levels. The wave `k` has the frequency `2`: it swings once while the universe grows and shrinks. The wave `l` has the frequency of the atom, and the two act on each other with the strength `a` of real light. Fix this strength, a time `T` and an error `ε`. Then there are numbers `K` and `N₀` such that the following holds, if the waves are measured in units of at least `N₀` quanta, for all numbers of quanta `n₀`, all sizes `M` and all energies `e` of the atom that obey the constraint `fits`.

* The law `U` of the whole exists, and it does the same at every time.
* The state `world` has the length one, and the law does nothing to it. **It never changes.** Its size has the same mean for ever, and the dipole of the atom is zero.
* This state is a mixture of histories (`Happens`). In them the universe grows from almost nothing and shrinks again, the light goes on, and the dipole of the atom turns with the light. The size obeys Friedmann's equation, and the atom obeys Schrödinger's equation in the moving wave. The time is the same in all of these statements.

Atom and wave have one frequency here. So the dipole would turn in the same way if the two did nothing to each other. A state in which the light moves the atom is in `Movedatom`. -/
theorem all_together [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ (f : κ → ℝ) {k l : κ}, k ≠ l → f k = 2 → ∀ N : κ → ℕ, (∀ j, N₀ ≤ N j) → ∀ (n₀ : κ →₀ ℕ) (M : ℕ) (e : ℝ), energy f n₀ + e + f l + a * root (N l) (n₀ l + 1) = 2 * M →
    ∃ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two), Evolves (apart f l e) U (fun _ => touch k l a N) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
      (‖world k l n₀ M K‖ = 1 ∧ (∀ t, U t (world k l n₀ M K) = world k l n₀ M K) ∧ shown (square (M + K)) (world k l n₀ M K) = 2 * M + K + 1 / 2 ∧ sees (beside dipole) (world k l n₀ M K) = 0) ∧
      Happens f k l (beats e (f l)) dipole (takes a) (fun i => root (N i) (n₀ i)) (M + K) U (world k l n₀ M K) T (2 * M + K + 1 / 2) ε := by
  refine (world_lives (κ := κ) a T0 e0).imp fun K h => h.imp fun N₀ h => ⟨h.1, fun f {k l} kl two N big n₀ M e fits => ?_⟩
  exact (world_law f k l a e N).imp fun U hU => ⟨hU.1, hU.2, world_rests kl two hU.1 fits h.1, h.2 f kl two N big n₀ M e fits U hU.1⟩

end final

#print axioms does_only
#print axioms takes_small
#print axioms law_exists
#print axioms world_law
#print axioms world_one
#print axioms world_still
#print axioms size_rests
#print axioms world_stays
#print axioms world_size
#print axioms estimates
#print axioms lives
#print axioms size_beside
#print axioms breathes
#print axioms any_atom
#print axioms world_dipole
#print axioms world_rests
#print axioms world_lives
#print axioms all_together
end Alltogether
