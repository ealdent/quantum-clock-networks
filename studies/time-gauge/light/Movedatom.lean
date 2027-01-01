import Twoways

/- **A universe in which the light moves an atom.** In `Alltogether` the atom has the frequency of its wave, and its dipole would turn in the same way if the two did nothing to each other. Here is a state in which the light does something to the atom. Space is closed and has a size. A wave `l` of the light drives an atom with two levels: the atom goes up when it takes a quantum, and it goes down when it gives one back. There are two ways in which atom and wave can share one quantum and stay as they are, and they have different energies. A third wave `c` makes up for the difference: the state is a sum of both ways, and in the second one the wave `c` has one quantum more. This state never changes, and in it the chance to find the atom up is one half at all times. In its histories the universe grows and shrinks, and the atom goes up and down with the wave `c` (`light_moves`). If light and atom do nothing to each other, this chance never changes, whatever the state is (`left_alone`). -/
namespace Movedatom
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only shown
open Stored Waveclocks Overtones Travels Anyroom
open Atomlight Truecounts Strength Truelight
open Friedmann (link burst term)
open Populated Onestate Oneatom Alltogether
open Lawstands (Two level glow_one dim_only)

open Twoways

section lives
variable {κ : Type*} [Countable κ]

/-- **What happens in a universe in which the light moves an atom.** The state `Φ` is a mixture of the histories `χ j`. `S` is the squared size. It consists of `D`, which does not swing, and of `A` and its adjoint, which do. `p` asks whether the atom is up. `E` is the mean of the squared size in the state itself, where it never changes, and `b` is a number between `-1 / 2` and `1 / 2`. All statements hold for all times `t` from zero to `T` and up to the error `ε`, and the time `t` is the same in all of them. -/
structure Stirs {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (k l c : κ) (S A D p : W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (Φ : Field κ W) (T E b ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) : Prop where
  /-- In each history every wave has a position on its circle at the time zero. -/
  phases : ∀ j i, ‖w j i‖ = 1
  /-- The chances of the histories add up to one. -/
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  /-- Taken together, the histories show at every time what the state shows, for everything that leaves the reversed hands of the three waves alone. This is everything that belongs to size, atom and other waves, and also the products of the reversed hands with such quantities. The numbers of quanta in the three waves are not among them. -/
  same : ∀ t, 0 ≤ t → t ≤ T → ∀ X : Field κ W →L[ℂ] Field κ W, (∀ i, i = k ∨ i = l ∨ i = c → X * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * X) → ‖∑ j, ⟪U t (χ j), X (U t (χ j))⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ ε * ‖X‖
  /-- The three waves of the light go on, each at its own frequency. -/
  light : ∀ t, 0 ≤ t → t ≤ T → ∀ i, i = k ∨ i = l ∨ i = c → ∑ j, ‖hand i (U t (χ j)) - (w j i * turn (-f i * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  /-- The squared size is its mean in this history times `1 + cos`. It grows from almost nothing, shrinks again to almost nothing, and the wave `k` shows how far this has gone. -/
  size : ∀ t, 0 ≤ t → t ≤ T → ∑ j, |shown S (U t (χ j)) - shown D (U t (χ j)) * (1 + (w j k * turn (-2 * t)).re)| ≤ ε * E
  /-- In each history the size swings nearly as far as it can. -/
  full : ∀ t, 0 ≤ t → t ≤ T → ∑ j, √(shown D (U t (χ j)) ^ 2 - reach A (U t (χ j)) ^ 2) ≤ ε * E
  /-- The chance to find the atom up is tied to the wave `c`: for positive `b` it is large where the wave has the position `-1` and small where it has the position `1`, and for negative `b` the other way round, at every time. -/
  level : ∀ t, 0 ≤ t → t ≤ T → |∑ j, (w j c * turn (-f c * t)).re * shown p (U t (χ j)) + b / 2| ≤ ε
  /-- **The atom goes up and down.** From the time zero to the time `t` the chance to find it up changes by at least `|b sin (f c t / 2)|`, added up over the histories. The chances of the histories are contained in `shown`. -/
  moves : ∀ t, 0 ≤ t → t ≤ T → |b| * |Real.sin (f c * t / 2)| - ε ≤ ∑ j, |shown p (U t (χ j)) - shown p (U 0 (χ j))|

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [Countable κ] in
/-- The level of an atom in the histories, if it is tied to a wave. The hand of the wave is `h`, and `P` asks whether the atom is up. -/
theorem level_goes {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {P h : V →L[ℂ] V} (sym : adjoint P = P) (small : ‖P‖ ≤ 1) {J : Type*} [Fintype J] {φ φ' : J → V} {z : J → ℂ} {x y ν b ε : ℝ} (one : ∑ j, ‖φ j‖ ^ 2 = 1) (one' : ∑ j, ‖φ' j‖ ^ 2 = 1) (z1 : ∀ j, ‖z j‖ = 1) (y0 : 0 ≤ y) (e0 : 2 * (y + 2 * ν) ≤ ε) (n0 : 0 ≤ ν)
    (goes : ∑ j, ‖h (φ j) - z j • φ j‖ ^ 2 ≤ y ^ 2) (goes' : ∑ j, ‖h (φ' j) - (z j * turn x) • φ' j‖ ^ 2 ≤ y ^ 2)
    (tie : ‖∑ j, ⟪φ j, adjoint h (P (φ j))⟫_ℂ - ((-b / 2 : ℝ) : ℂ)‖ ≤ 2 * ν) (tie' : ‖∑ j, ⟪φ' j, adjoint h (P (φ' j))⟫_ℂ - ((-b / 2 : ℝ) : ℂ)‖ ≤ 2 * ν) :
    |∑ j, (z j * turn x).re * (⟪φ' j, P (φ' j)⟫_ℂ).re + b / 2| ≤ ε ∧ |b| * |Real.sin (x / 2)| - ε ≤ ∑ j, |(⟪φ' j, P (φ' j)⟫_ℂ).re - (⟪φ j, P (φ j)⟫_ℂ).re| := by
  have real : ∀ v : V, ⟪v, P v⟫_ℂ = ((⟪v, P v⟫_ℂ).re : ℂ) := fun v => by
    have r : conj ⟪v, P v⟫_ℂ = ⟪v, P v⟫_ℂ := by rw [inner_conj_symm, ← adjoint_inner_right, sym]
    exact (Complex.conj_eq_iff_re.mp r).symm
  constructor
  · have t := Swings.tied (b := h) (P := P) (p := 1) one' y0 small goes' tie'
    have r := (Complex.abs_re_le_norm _).trans t
    have e : ∀ j, (conj (z j * turn x) * ⟪φ' j, P (φ' j)⟫_ℂ).re = (z j * turn x).re * (⟪φ' j, P (φ' j)⟫_ℂ).re := fun j => by
      rw [real, Complex.re_mul_ofReal, Complex.conj_re, Complex.ofReal_re]
    rw [Complex.sub_re, Complex.re_sum, Finset.sum_congr rfl fun j _ => e j, Complex.ofReal_re, neg_div, sub_neg_eq_add] at r
    linarith
  · have t := Swings.change (b := h) (P := P) (p := 1) one one' z1 (turn_norm x) y0 small goes goes' tie tie'
    have e : ∀ j, ‖⟪φ' j, P (φ' j)⟫_ℂ - ⟪φ j, P (φ j)⟫_ℂ‖ = |(⟪φ' j, P (φ' j)⟫_ℂ).re - (⟪φ j, P (φ j)⟫_ℂ).re| := fun j => by
      rw [real (φ' j), real (φ j), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_re]
    rw [Finset.sum_congr rfl fun j _ => e j, Swings.way, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two] at t
    linarith

/-- **The histories of such a state**, for everything that is a `Stage`. The numbers `K` and `N₀` depend only on the time `T`, the strength `a` and the error `ε`. -/
theorem moved_lives [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {k l c : κ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A D B g : W →L[ℂ] W} {Gu Gl : ℕ → W} {p : W →L[ℂ] W} {e ω : ℝ} {N : κ → ℕ} {n₀ : κ →₀ ℕ} {M : ℕ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {u v : ℝ} {Φ : Field κ W},
    Stage R Gu Gl p A D B g (M + K) a e ω → ‖g‖ ≤ |a| → ‖p‖ ≤ 1 → k ≠ l → c ≠ l → c ≠ k → f k = 2 → (∀ j, N₀ ≤ N j) → Evolves (law f R) U (fun _ => glow (only_l g l) N {k, l, c}) → u ^ 2 + v ^ 2 = 1 → Φ = moved Gu Gl k l c n₀ M K u v → (∀ t, U t Φ = Φ) →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), Stirs f k l c (D + (A + adjoint A)) A D p U Φ T (2 * M + K + 1 / 2) (u * v) ε χ w ∧
      ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive (only_l g l) (fun i => -f i) {k, l, c} fun i => root (N i) (n₀ i) * w j i)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2 := by
  obtain ⟨q, K, L, N₀, c0, c1, c2, c5, c3, c4, K0, L0, N0, n1, n2, n3, n4, n5⟩ := numbers (T := T) (abs_nonneg a) e0
  refine ⟨K, N₀, K0, fun {W} _ _ _ {f k l c R A D B g Gu Gl p e ω N n₀ M U u v Φ} h hg hp kl cl ck two big hU unit hΦ rest => ?_⟩
  have N1 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero N0
  have big' : ∀ j, (N₀ : ℝ) ≤ N j := fun j => by exact_mod_cast big j
  have hη : ∀ j, √(1 / (N j : ℝ)) ≤ √(1 / N₀) := fun j => Real.sqrt_le_sqrt (one_div_le_one_div_of_le N1 (big' j))
  have hδ : ∀ j, √((K : ℝ) / N j) ≤ √(K : ℝ) * √(1 / N₀) := fun j => by
    rw [div_eq_mul_one_div, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hη j) (Real.sqrt_nonneg _)
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := moved_histories h kl cl ck two K0 le_rfl hU unit hΦ rest L0 hη T0 hδ hg rfl rfl rfl rfl
  set ν : ℝ := T * (|a| * (2 * (L * √(1 / N₀)))) with hν
  set y : ℝ := 2 / √(L : ℝ) + 2 * ν with hy
  have ν0 : 0 ≤ ν := by positivity
  have y0 : 0 ≤ y := by positivity
  have y2 : y ≤ 2 * q := by linarith
  have six : 2 * (y + 2 * ν) ≤ ε := by
    have a1 : 6 * q ≤ ε := (abs_le_of_sq_le_sq' (by nlinarith) e0.le).2
    linarith
  obtain ⟨s0, s3, -⟩ := estimates (K := K) (M := M) (C := ((M + K : ℕ) : ℝ)) (E := 2 * M + K + 1 / 2) c0 c1 c2 e0 (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero K0) n1 (by push_cast; ring) rfl ν0 y0 n3 y2
  have s1 : √(68 * q) * (2 * M + K + 1 / 2) ≤ ε * (2 * M + K + 1 / 2) := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨e0.le, c2⟩) (by positivity)
  have s4 : 4 * √(68 * q) ≤ ε ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (sq_nonneg ε)).2
    have e4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
    rw [mul_pow, Real.sq_sqrt (by positivity), e4]
    linarith
  have len : ∀ t, ∑ j, ‖U t (χ j)‖ ^ 2 = 1 := fun t => by simpa only [LinearIsometryEquiv.norm_map] using sum
  have levels : ∀ t, 0 ≤ t → t ≤ T → |∑ j, (w j c * turn (-f c * t)).re * shown p (U t (χ j)) + u * v / 2| ≤ ε ∧ |u * v| * |Real.sin (f c * t / 2)| - ε ≤ ∑ j, |shown p (U t (χ j)) - shown p (U 0 (χ j))| := fun t t0 tT => by
    have g0 := (all 0 le_rfl T0).2.1 c (by simp)
    simp only [mul_zero, show turn 0 = 1 by simp [turn], mul_one] at g0
    have small : 2 * ν * ‖p‖ ≤ 2 * ν := mul_le_of_le_one_right (by positivity) hp
    have r := level_goes (V := Field κ W) (P := beside p) (h := hand c) (b := u * v) ((beside_star p).trans (congrArg _ h.sym)) ((beside_norm p).trans hp) (len 0) (len t) (fun j => w1 j c) y0 six ν0 g0 ((all t t0 tT).2.1 c (by simp)) ((all 0 le_rfl T0).2.2.2.2.1.trans small) ((all t t0 tT).2.2.2.2.1.trans small)
    rwa [show -f c * t / 2 = -(f c * t / 2) by ring, Real.sin_neg, abs_neg] at r
  refine ⟨J, i, χ, w, ⟨w1, sum, fun t t0 tT X hX => ((all t t0 tT).1 X hX).trans (mul_le_mul_of_nonneg_right (by linarith) X.opNorm_nonneg), fun t t0 tT i hi => ((all t t0 tT).2.1 i hi).trans (pow_le_pow_left₀ y0 (by linarith) 2), fun t t0 tT => ((Finset.sum_le_sum fun j _ => as_seen A D (U t (χ j)) _).trans ((all t t0 tT).2.2.2.1)).trans (s0.trans s1), fun t t0 tT => ?_, fun t t0 tT => (levels t t0 tT).1, fun t t0 tT => (levels t t0 tT).2⟩, fun t t0 tT m hm => ?_⟩
  · refine misses (r := fun j => reach A (U t (χ j))) (d := fun j => ‖2 * ⟪U t (χ j), beside A (U t (χ j))⟫_ℂ - w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖) (fun j => mul_nonneg zero_le_two (norm_nonneg _)) (fun j => lift h.leA (U t (χ j))) (fun j => ?_) (by positivity) e0.le ?_ ((all t t0 tT).2.2.2.1.trans s0) s4
    · have pos : 0 ≤ shown D (U t (χ j)) := (mul_nonneg zero_le_two (norm_nonneg _)).trans (lift h.leA (U t (χ j)))
      have n : ‖w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖ = shown D (U t (χ j)) := by rw [norm_mul, norm_mul, w1, turn_norm, Complex.norm_real, Real.norm_of_nonneg pos, one_mul, one_mul]
      have m : ‖2 * ⟪U t (χ j), beside (κ := κ) A (U t (χ j))⟫_ℂ‖ = reach A (U t (χ j)) := by rw [norm_mul, Complex.norm_ofNat, reach]
      have := norm_sub_norm_le (w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)) (2 * ⟪U t (χ j), beside (κ := κ) A (U t (χ j))⟫_ℂ)
      rwa [n, m, norm_sub_rev] at this
    · have := (abs_le.mp (((all t t0 tT).2.2.1).trans s3)).2
      linarith
  refine ((all t t0 tT).2.2.2.2.2 m hm).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ t0) 2)
  have : 2 * |a| * (y + (√(K : ℝ) * √(1 / N₀) + L * √(1 / N₀) + 2 * ν)) ≤ 2 * |a| * (5 * q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

omit [Countable κ] in
/-- **What happens in the universe**, with the size and the atom apart. `P` is the law of the atom alone, `r` asks whether the atom is up, `g` is what it does when it takes up a quantum, and `ρ i` is the strength of the wave `i`. The state `Φ` is a mixture of finitely many histories `χ j`, with a position `w j i` of each wave.

* `Stirs`: the light goes on, the universe grows from almost nothing and shrinks again, and the atom goes up and down. All errors are at most `ε`.
* In each history the mean of the squared size obeys Friedmann's equation `Breathes`. What is missing is the number `q j ^ 2`, which does not change, and all `q j` together are at most `ε E`.
* The atom obeys Schrödinger's equation in the moving wave `l`, up to the error `t ε`. -/
def Happens [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (f : κ → ℝ) (k l c : κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (r g : Q →L[ℂ] Q) (ρ : κ → ℝ) (C : ℕ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Φ : Field κ (Field Unit Q)) (T E b ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (q : J → ℝ), Stirs f k l c (square C) (grow C) (stay C) (beside r) U Φ T E b ε χ w ∧
    (∑ j, q j ≤ ε * E ∧ ∀ j, 0 ≤ q j ∧ Breathes (fun t => shown (square C) (U t (χ j))) (shown (stay C) (χ j)) (q j ^ 2)) ∧
    ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → Q ≃ₗᵢ[ℂ] Q, (∀ j, Evolves P (m j) (drive (only_l g l) (fun i => -f i) {k, l, c} fun i => ρ i * w j i)) → ∑ j, ‖U t (χ j) - law f (sizes (m j)) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2

/-- **The histories, with the size and the atom apart**, for matter of any kind that is a `Stage` together with the size. -/
theorem any_moved [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k l c : κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {B r g : Q →L[ℂ] Q} {Gu Gl : ℕ → Field Unit Q} {e ω : ℝ} {N : κ → ℕ} {n₀ : κ →₀ ℕ} {M : ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {u v : ℝ} {Φ : Field κ (Field Unit Q)},
    Stage (sizes P) Gu Gl (beside r) (grow (M + K)) (stay (M + K)) (beside B) (beside g) (M + K) a e ω → ‖beside (κ := Unit) g‖ ≤ |a| → ‖beside (κ := Unit) r‖ ≤ 1 → k ≠ l → c ≠ l → c ≠ k → f k = 2 → (∀ j, N₀ ≤ N j) → Evolves (law f (sizes P)) U (fun _ => glow (does (only_l g l)) N {k, l, c}) → u ^ 2 + v ^ 2 = 1 → Φ = moved Gu Gl k l c n₀ M K u v → (∀ t, U t Φ = Φ) →
    Happens f k l c P r g (fun i => root (N i) (n₀ i)) (M + K) U Φ T (2 * M + K + 1 / 2) (u * v) ε := by
  obtain ⟨K, N₀, K0, all⟩ := moved_lives (κ := κ) a T0 e0
  refine ⟨K, N₀, K0, fun {Q} _ _ _ {f k l c P B r g Gu Gl e ω N n₀ M U u v Φ} h hg hr kl cl ck two big hU unit hΦ rest => ?_⟩
  have hU' := hU
  rw [does_only] at hU'
  obtain ⟨J, i, χ, w, H, obeys⟩ := all h hg hr kl cl ck two big hU' unit hΦ rest
  have sum : ∑ j, √(shown (stay (M + K)) (χ j) ^ 2 - reach (grow (M + K)) (χ j) ^ 2) ≤ ε * (2 * M + K + 1 / 2) :=
    (Finset.sum_le_sum fun j _ => le_of_eq (by rw [(kept hU (M + K) (χ j) 0).1, (kept hU (M + K) (χ j) 0).2])).trans (H.full 0 le_rfl T0)
  exact ⟨J, i, χ, w, _, H, ⟨sum, fun j => ⟨Real.sqrt_nonneg _, breathes hU (M + K) (χ j)⟩⟩, fun t t0 tT m hm => obeys t t0 tT (fun j => sizes (m j)) fun j => size_beside (fun i => ⟨root_nonneg _ _, root_le_one _ _⟩) (H.phases j) (hm j)⟩

/-- Asks whether the atom is up. -/
noncomputable def upper : Two →L[ℂ] Two := Friedmann.step (level true) (level true)

/-- **The state of the universe of this file**, with an atom with two levels. -/
noncomputable def stirred (k l c : κ) (n₀ : κ →₀ ℕ) (M K : ℕ) (θ : ℝ) : Field κ (Field Unit Two) := moved (place true) (place false) k l c n₀ M K (Real.cos θ) (Real.sin θ)

/-- The law of light, size and atom if they do nothing to each other. The atom has the frequency `f l + f c cos (2 θ)`. -/
noncomputable def idle (f : κ → ℝ) (l c : κ) (e θ t : ℝ) : Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two) := law f (sizes (beats e (f l + f c * Real.cos (2 * θ)))) t

omit [Countable κ] in
theorem upper_small : ‖beside (κ := Unit) upper‖ ≤ 1 := (beside_norm _).trans (step_small true true)

/-- The angle `θ` for a given strength. The frequency of the wave `c` has to be at least twice the strength. -/
theorem angle {s F : ℝ} (F0 : 0 < F) (le : 2 * |s| ≤ F) : ∃ θ, F * Real.sin (2 * θ) = 2 * s := by
  obtain ⟨h1, h2⟩ := abs_le.mp (show |s| ≤ F / 2 by linarith)
  refine ⟨Real.arcsin (2 * s / F) / 2, ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arcsin (by rw [le_div_iff₀ F0]; linarith) (by rw [div_le_iff₀ F0]; linarith), mul_div_cancel₀ _ F0.ne']

omit [CompleteSpace W] in
/-- What a law of the rest leaves alone never changes its mean, if light and rest do nothing to each other. -/
theorem mean_alone {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : W →L[ℂ] W} {t : ℝ} (f : κ → ℝ) (h : ∀ x, A (R t x) = R t (A x)) (v : Field κ W) : shown A (law f R t v) = shown A v := by
  have m := Friedmann.later (κ := κ) (f := f) A 1 t (fun x => by rw [one_smul]; exact h x) v
  rw [one_mul] at m
  exact congrArg Complex.re m

theorem upper_beats (e ω t : ℝ) (x : Two) : upper (beats e ω t x) = beats e ω t (upper x) := by
  have i := LinearIsometryEquiv.inner_map_map (beats e ω t) (level true) x
  rw [beats_level, inner_smul_left] at i
  have o : turn (-(e + if true then ω else 0) * t) * conj (turn (-(e + if true then ω else 0) * t)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  rw [upper, Friedmann.step_at, Friedmann.step_at, map_smul, beats_level, smul_smul, ← i, mul_right_comm, mul_comm (conj _), o, one_mul]

theorem upper_sizes (e ω t : ℝ) (x : Field Unit Two) : beside (κ := Unit) upper (sizes (beats e ω) t x) = sizes (beats e ω) t (beside (κ := Unit) upper x) :=
  same fun n => by rw [beside_at, sizes, law, swing_at, swing_at, beside_at, map_smul, upper_beats]

/-- **Without the interaction the atom never goes up or down**, whatever the state is. The chance to find it up is the same at all times. -/
theorem left_alone (f : κ → ℝ) (l c : κ) (e θ t : ℝ) (v : Field κ (Field Unit Two)) : shown (beside upper) (idle f l c e θ t v) = shown (beside upper) v :=
  mean_alone (W := Field Unit Two) (R := sizes (beats e (f l + f c * Real.cos (2 * θ)))) (A := beside upper) f (upper_sizes e _ t) v

/-- The state as a whole: it has the length one, it never changes, its size is always the same, and the chance to find the atom up is one half. -/
theorem stirred_rests [DecidableEq κ] {a e θ : ℝ} {f : κ → ℝ} {k l c : κ} {N : κ → ℕ} {n₀ : κ →₀ ℕ} {M K : ℕ} {U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)} (kl : k ≠ l) (cl : c ≠ l) (ck : c ≠ k) (two : f k = 2) (hU : Evolves (idle f l c e θ) U fun _ => glow (does (only_l (takes a) l)) N {k, l, c})
    (strong : f c * Real.sin (2 * θ) = 2 * (a * root (N l) (n₀ l + 1))) (fits : energy f n₀ + e + f l + f c * Real.cos θ ^ 2 = 2 * M) (K0 : K ≠ 0) :
    ‖stirred k l c n₀ M K θ‖ = 1 ∧ (∀ t, U t (stirred k l c n₀ M K θ) = stirred k l c n₀ M K θ) ∧ shown (square (M + K)) (stirred k l c n₀ M K θ) = 2 * M + K + 1 / 2 ∧ shown (beside upper) (stirred k l c n₀ M K θ) = 1 / 2 := by
  have h := stage (M + K) a e (f l + f c * Real.cos (2 * θ))
  have unit := Real.cos_sq_add_sin_sq θ
  have hU' := hU
  rw [does_only] at hU'
  have rest := fun t => moved_still (n₀ := n₀) (M := M) (K := K) h kl cl ck two hU' rfl strong fits t
  refine ⟨moved_one h ck unit n₀ M K0, rest, (size_rests hU rest (M + K)).trans ?_, ?_⟩
  · exact (congrArg Complex.re (moved_mean h ck unit K0 le_rfl)).trans (Complex.ofReal_re _)
  · refine (congrArg Complex.re (moved_half h ck unit M K0)).trans ?_
    norm_num

/-- **The histories of this universe**, for every law of the kind in question. -/
theorem stirred_happens [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ (f : κ → ℝ) {k l c : κ}, k ≠ l → c ≠ l → c ≠ k → f k = 2 → ∀ N : κ → ℕ, (∀ j, N₀ ≤ N j) → ∀ (n₀ : κ →₀ ℕ) (M : ℕ) (e θ : ℝ), f c * Real.sin (2 * θ) = 2 * (a * root (N l) (n₀ l + 1)) → energy f n₀ + e + f l + f c * Real.cos θ ^ 2 = 2 * M →
    ∀ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two), Evolves (idle f l c e θ) U (fun _ => glow (does (only_l (takes a) l)) N {k, l, c}) →
      Happens f k l c (beats e (f l + f c * Real.cos (2 * θ))) upper (takes a) (fun i => root (N i) (n₀ i)) (M + K) U (stirred k l c n₀ M K θ) T (2 * M + K + 1 / 2) (Real.sin (2 * θ) / 2) ε := by
  obtain ⟨K, N₀, K0, all⟩ := any_moved (κ := κ) a T0 e0
  refine ⟨K, N₀, K0, fun f {k l c} kl cl ck two N big n₀ M e θ strong fits U hU => ?_⟩
  have b : Real.sin (2 * θ) / 2 = Real.cos θ * Real.sin θ := by rw [Real.sin_two_mul]; ring
  rw [b]
  exact all (stage (M + K) a e (f l + f c * Real.cos (2 * θ))) (takes_small a) upper_small kl cl ck two big hU (Real.cos_sq_add_sin_sq θ) rfl (stirred_rests kl cl ck two hU strong fits K0).2.1

/-- **The light moves the atom, in a universe that never changes.** Space is closed. The universe has a size, and it contains light with any number of waves and an atom with two levels. The wave `k` has the frequency `2`: it swings once while the universe grows and shrinks. The wave `l` drives the atom: the atom goes up when it takes a quantum out of this wave and goes down when it gives one back, with the strength `a` of real light. A third wave `c` does nothing to the atom. Fix the strength, a time `T` and an error `ε`. Then there are numbers `K` and `N₀` such that the following holds, if the waves are measured in units of at least `N₀` quanta, for all numbers of quanta `n₀`, all sizes `M`, all energies `e` of the atom and all angles `θ` with two properties. The strength of the interaction in this state is `f c sin (2 θ) / 2` (`strong`). There is such an angle for every strength up to `f c / 2` (`angle`). And the constraint holds (`fits`).

* The law `U` of the whole exists, and it does the same at every time.
* The state `stirred` has the length one, and the law does nothing to it. **It never changes.** Its size has the same mean for ever, and the chance to find the atom up is one half.
* This state is a mixture of histories (`Happens`). In them the universe grows from almost nothing and shrinks again, and the size obeys Friedmann's equation. The light goes on. The atom obeys Schrödinger's equation in the moving wave `l`, and it goes up and down with the frequency of the wave `c`: from the time zero to the time `t` its chance to be up changes by at least `|sin (2 θ) sin (f c t / 2)| / 2`, up to `ε`. The time is the same in all of these statements.
* It is the light that does this. Without the interaction the chance to be up never changes, in no state at all (`left_alone`). -/
theorem light_moves [DecidableEq κ] {T ε : ℝ} (a : ℝ) (T0 : 0 ≤ T) (e0 : 0 < ε) : ∃ K N₀ : ℕ, K ≠ 0 ∧ ∀ (f : κ → ℝ) {k l c : κ}, k ≠ l → c ≠ l → c ≠ k → f k = 2 → ∀ N : κ → ℕ, (∀ j, N₀ ≤ N j) → ∀ (n₀ : κ →₀ ℕ) (M : ℕ) (e θ : ℝ), f c * Real.sin (2 * θ) = 2 * (a * root (N l) (n₀ l + 1)) → energy f n₀ + e + f l + f c * Real.cos θ ^ 2 = 2 * M →
    ∃ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two), Evolves (idle f l c e θ) U (fun _ => glow (does (only_l (takes a) l)) N {k, l, c}) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
      (‖stirred k l c n₀ M K θ‖ = 1 ∧ (∀ t, U t (stirred k l c n₀ M K θ) = stirred k l c n₀ M K θ) ∧ shown (square (M + K)) (stirred k l c n₀ M K θ) = 2 * M + K + 1 / 2 ∧ shown (beside upper) (stirred k l c n₀ M K θ) = 1 / 2) ∧
      Happens f k l c (beats e (f l + f c * Real.cos (2 * θ))) upper (takes a) (fun i => root (N i) (n₀ i)) (M + K) U (stirred k l c n₀ M K θ) T (2 * M + K + 1 / 2) (Real.sin (2 * θ) / 2) ε ∧
      ∀ t v, shown (beside upper) (idle f l c e θ t v) = shown (beside upper) v := by
  refine (stirred_happens (κ := κ) a T0 e0).imp fun K h => h.imp fun N₀ h => ⟨h.1, fun f {k l c} kl cl ck two N big n₀ M e θ strong fits => ?_⟩
  exact (law_exists (beats_cont e _) (beats_group e _) f (only_l (takes a) l) N {k, l, c}).imp fun U hU => ⟨hU.1, hU.2, stirred_rests kl cl ck two hU.1 strong fits h.1, h.2 f kl cl ck two N big n₀ M e θ strong fits U hU.1, left_alone f l c e θ⟩

omit [Countable κ] in
/-- **How much the atom moves.** The number in `light_moves` is the strength of the interaction divided by the frequency of the wave `c`. -/
theorem by_strength {F θ g : ℝ} (F0 : 0 < F) (strong : F * Real.sin (2 * θ) = 2 * g) : |Real.sin (2 * θ) / 2| = |g| / F := by
  have h : Real.sin (2 * θ) / 2 = g / F := by field_simp; linarith
  rw [h, abs_div, abs_of_pos F0]

omit [Countable κ] in
/-- Numbers that fit together. The waves `k`, `l`, `c` have the frequencies 2, 7 and 2, the strength is 1, and the size starts at its lowest level. -/
theorem numbers_fit [DecidableEq κ] {k l c : κ} (kl : k ≠ l) (cl : c ≠ l) (N₀ : ℕ) : ∃ (f : κ → ℝ) (n₀ : κ →₀ ℕ) (e : ℝ), f k = 2 ∧ f c = 2 ∧
    f c * Real.sin (2 * (Real.pi / 4)) = 2 * (1 * root (N₀ + 1) (n₀ l + 1)) ∧ energy f n₀ + e + f l + f c * Real.cos (Real.pi / 4) ^ 2 = 2 * ((0 : ℕ) : ℝ) := by
  have s2 : Real.sin (2 * (Real.pi / 4)) = 1 := by rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have full : root (N₀ + 1) (N₀ + 1) = 1 := by
    have h : ((N₀ : ℝ) + 1) ≠ 0 := by positivity
    simp [root, div_self h]
  obtain ⟨f, fk, fc⟩ : ∃ f : κ → ℝ, f k = 2 ∧ f c = 2 := ⟨fun i => if i = l then 7 else 2, by simp [kl], by simp [cl]⟩
  obtain ⟨n₀, nl⟩ : ∃ n₀ : κ →₀ ℕ, n₀ l + 1 = N₀ + 1 := ⟨Finsupp.single l N₀, by simp⟩
  refine ⟨f, n₀, -(energy f n₀ + f l + f c * Real.cos (Real.pi / 4) ^ 2), fk, fc, ?_, ?_⟩
  · rw [fc, s2, nl, full]; norm_num
  · push_cast; ring

/-- The same with another name for the number `b`. -/
theorem renamed [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k l c : κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {r g : Q →L[ℂ] Q} {ρ : κ → ℝ} {C : ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Φ : Field κ (Field Unit Q)} {T E b b' ε : ℝ} (e : b = b') (h : Happens f k l c P r g ρ C U Φ T E b ε) : Happens f k l c P r g ρ C U Φ T E b' ε := e ▸ h

/-- **There is such a universe.** With the numbers of `numbers_fit` all conditions of `light_moves` are met. The law exists, the state has the length one and never changes, and in its histories the size swings, the light goes on, and the chance to find the atom up changes by at least `|sin t| / 2` from the time zero to the time `t`, up to `ε`. -/
theorem one_universe [DecidableEq κ] {k l c : κ} (kl : k ≠ l) (cl : c ≠ l) (ck : c ≠ k) {T ε : ℝ} (T0 : 0 ≤ T) (e0 : 0 < ε) :
    ∃ (K : ℕ) (f : κ → ℝ) (N : κ → ℕ) (n₀ : κ →₀ ℕ) (e : ℝ), f k = 2 ∧ f c = 2 ∧ ∃ U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two),
      Evolves (idle f l c e (Real.pi / 4)) U (fun _ => glow (does (only_l (takes 1) l)) N {k, l, c}) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
      ‖stirred k l c n₀ 0 K (Real.pi / 4)‖ = 1 ∧ (∀ t, U t (stirred k l c n₀ 0 K (Real.pi / 4)) = stirred k l c n₀ 0 K (Real.pi / 4)) ∧
      Happens f k l c (beats e (f l + f c * Real.cos (2 * (Real.pi / 4)))) upper (takes 1) (fun i => root (N i) (n₀ i)) (0 + K) U (stirred k l c n₀ 0 K (Real.pi / 4)) T (2 * (0 : ℕ) + K + 1 / 2) (1 / 2) ε := by
  refine Exists.elim (light_moves (κ := κ) (T := T) (ε := ε) 1 T0 e0) fun K h => Exists.elim h fun N₀ h => ?_
  refine Exists.elim (numbers_fit kl cl N₀) fun f p => Exists.elim p fun n₀ p => Exists.elim p fun e p => ?_
  have h := h.2 f kl cl ck p.1 (fun _ => N₀ + 1) (fun _ => Nat.le_succ _) n₀ 0 e (Real.pi / 4) p.2.2.1 p.2.2.2
  have b : Real.sin (2 * (Real.pi / 4)) / 2 = 1 / 2 := by rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact ⟨K, f, fun _ => N₀ + 1, n₀, e, p.1, p.2.1, h.imp fun U h => ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2.1, renamed b h.2.2.2.1⟩⟩

end lives

#print axioms level_goes
#print axioms moved_lives
#print axioms any_moved
#print axioms upper_small
#print axioms angle
#print axioms mean_alone
#print axioms upper_beats
#print axioms upper_sizes
#print axioms left_alone
#print axioms stirred_rests
#print axioms stirred_happens
#print axioms light_moves
#print axioms by_strength
#print axioms numbers_fit
#print axioms renamed
#print axioms one_universe
end Movedatom
