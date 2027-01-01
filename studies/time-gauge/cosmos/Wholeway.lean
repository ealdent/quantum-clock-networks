import Everyfield

/- **Nearly all of a state is followed until just before each history leaves a region.**

`Mostgood.most_always` shows for a given time `T` that nearly all of a state follows Schrödinger's equation for this time, except for the starts whose history leaves the region before. How long a history stays in the region depends on its start, so no single time `T` is right for all of them.

**What is proved.** Here the time is cut into steps `T 0 = 0, T 1, …, T J`. Each start is followed up to the last step for which its history still stays in the region `k` with momenta of at most `b` (`Followed`). All starts in `k₀` that are not followed like this have together at most the share `ε` of the state, and the starts that are have at least a fixed part of it (`most_steps`). The state is any state that obeys the equation and has bounded momenta near `k₀`.

**What this does not show.** For each step there is its own family of packets. The number of steps is finite and is chosen before the large number `K`; more steps or longer ones need a larger `K`. What happens after the last step is not said. -/
namespace Wholeway
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Mostof Mostgood Mostgravity Moststates Anygoes

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {X : Type*} [Fintype X]

/-- **A start that is followed to the end.** The times `T 0, T 1, …, T J` are steps. The start is counted in `Near`. For one of these steps its history lasts for the time `T j`, the content follows the equation of Schrödinger along it, and the history does not last until the next step. The last step has no next one. -/
def Followed (C : X → Law ι W) (N : X → (ι → ℝ) → ℝ) (k₀ k : Set (ι → ℝ)) (ρ δ b η : ℝ) (J : ℕ) (T : ℕ → ℝ) (q : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (x : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → W) (z : (ι → ℝ) × (ι → ℝ)) : Prop :=
  z ∈ Near C k₀ ρ δ ∧ ∃ j ≤ J, z ∈ Lasts (total fun x => times (C x) (N x)) (T j) k b ∧ Schrodinger (fun s => ∑ y, N y (q j z s) • (C y).energy (q j z s)) (T j) η (x j z) ∧ (j < J → z ∉ Lasts (total fun x => times (C x) (N x)) (T (j + 1)) k b)

omit [Fintype X] in
/-- No history is too short for the time zero. -/
theorem lasts_zero (L : Law ι W) {k : Set (ι → ℝ)} {b : ℝ} {z : (ι → ℝ) × (ι → ℝ)} (hz : z.1 ∈ k) (hp : ‖z.2‖ ≤ b) : z ∈ Lasts L 0 k b := by
  refine ⟨fun s => z.1 + s • speed L z.2 z.1, fun s => z.2 + s • fun i => -(1 / 2) * hill (ham L z.2) z.1 i, ⟨fun s hs i => ?_, fun s hs i => ?_⟩, by simp, by simp, fun s hs => ?_⟩
  all_goals obtain rfl : s = 0 := le_antisymm hs.2 hs.1
  · have : HasDerivAt (fun s : ℝ => z.1 i + s * speed L z.2 z.1 i) (1 * speed L z.2 z.1 i) 0 := ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
    simpa using this
  · have : HasDerivAt (fun s : ℝ => z.2 i + s * (-(1 / 2) * hill (ham L z.2) z.1 i)) (1 * (-(1 / 2) * hill (ham L z.2) z.1 i)) 0 := ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
    simpa using this
  · simpa using ⟨hz, hp⟩

omit [DecidableEq ι] [Fintype X] in
/-- The momentum of a start in `Near` is at most `|ρ|`. -/
theorem near_norm {C : X → Law ι W} {k₀ : Set (ι → ℝ)} {ρ δ : ℝ} {z : (ι → ℝ) × (ι → ℝ)} (hz : z ∈ Near C k₀ ρ δ) : ‖z.2‖ ≤ |ρ| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg ρ)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact sq_le_sq.mp ((Finset.single_le_sum (f := fun i => z.2 i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hz.2.1)

/-- Of the numbers up to `J` with a property that holds for zero, one is the largest. -/
theorem largest (P : ℕ → Prop) (J : ℕ) (P0 : P 0) : ∃ j ≤ J, P j ∧ (j < J → ¬P (j + 1)) := by
  classical
  refine ⟨Nat.findGreatest P J, Nat.findGreatest_le J, Nat.findGreatest_spec (Nat.zero_le J) P0, fun h a => ?_⟩
  have := Nat.le_findGreatest (P := P) (Nat.succ_le_of_lt h) a
  omega

/-- If each of finitely many kinds has a small sum and everything is of one of these kinds, then the whole sum is small. -/
theorem cover_sum {Y : Type*} [DecidableEq Y] {f : Y → ℝ} (f0 : ∀ x, 0 ≤ f x) (P : ℕ → Y → Prop) {J : ℕ} {S : Finset Y} (cover : ∀ x ∈ S, ∃ j ≤ J, P j x) {r : ℝ} (small : ∀ j ≤ J, ∀ S' : Finset Y, (∀ x ∈ S', x ∈ S ∧ P j x) → ∑ x ∈ S', f x ≤ r) : ∑ x ∈ S, f x ≤ (J + 1) * r := by
  classical
  have inside : S ⊆ (Finset.range (J + 1)).biUnion fun j => S.filter (P j) := fun x hx => by
    obtain ⟨j, hj, h⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, h⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg inside fun x _ _ => f0 x).trans ((Wholeweight.few_sum f0 _ _).trans ((Finset.sum_le_sum fun j hj => small j (by have := Finset.mem_range.mp hj; omega) _ fun x hx => Finset.mem_filter.mp hx).trans_eq ?_))
  simp

/-- The starts of `Near` whose history lasts are a closed and bounded set. -/
theorem near_lasts_compact [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {ρ δ b T : ℝ} (ρ0 : 0 ≤ ρ) (T0 : 0 ≤ T) : IsCompact (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b) := by
  obtain ⟨C', N', o', -, sN', alike, at', -⟩ := stand_ins_in Uo o self sN hk within
  have cN : IsCompact (Near C k₀ ρ δ) := near_compact o' hk₀ (fun q hq x p => (at' q (sub hq) x).2.2 p) ρ0 δ
  have e : Lasts (total fun x => times (C x) (N x)) T k b = Lasts (total fun x => times (C' x) (N' x)) T k b := by
    ext z
    constructor
    · rintro ⟨q, p, y, a, c, stays⟩
      exact ⟨q, p, motion_same (fun s hs => alike _ (stays s hs).1) y, a, c, stays⟩
    · rintro ⟨q, p, y, a, c, stays⟩
      exact ⟨q, p, motion_same (fun s hs => (alike _ (stays s hs).1).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩) y, a, c, stays⟩
  rw [e]
  exact lasts_compact (total_smooth fun x => times_smooth (o' x) (sN' x)) T0 hk b cN

/-- The three parts of the error are together at most `ε`, if the part with the slopes of the state is at most `ε / 3` and `K` is large. -/
theorem parts_small {E D P ε η δ ρ : ℝ} (E0 : 0 ≤ E) (ε0 : 0 < ε) (η0 : 0 < η) (δ0 : 0 < δ) (ρ0 : 0 < ρ) (hρ : 3 * E * (P ^ 2 + 1) / ε ≤ ρ ^ 2) {K : ℝ} (K1 : 1 ≤ K) (hK : max (3 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * ε)) (3 * D / (η ^ 2 * ε)) ≤ K) {I : ℝ} (I0 : 0 ≤ I) :
    (E * (P ^ 2 + 1 / K) / ρ ^ 2 + E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) + D / (η * √K) ^ 2) * I ≤ ε * I :=
  mul_le_mul_of_nonneg_right (small_parts E0 ε0 η0 δ0 ρ0 hρ K1 ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hK)) I0

/-- A momentum from which on only a small share of the state has larger ones. -/
theorem fast_enough {E P ε : ℝ} (E0 : 0 ≤ E) (ε0 : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ 3 * E * (P ^ 2 + 1) / ε ≤ ρ ^ 2 :=
  ⟨√(3 * E * (P ^ 2 + 1) / ε + 1), by positivity, by rw [Real.sq_sqrt (by positivity)]; linarith⟩

/-- **Nearly all of a state is followed to the end.** As `Mostgood.most_always`, but the time is not the same for all starts: each one is followed in steps as long as its history lasts in `k` with momenta of at most `b`. All starts with places in `k₀` that are not followed to the end have together at most the share `ε` of the state on `B`. The bound `ρ` for the momenta of the starts that are followed does not depend on the steps. -/
theorem most_steps [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ (J : ℕ) (T : ℕ → ℝ) (b : ℝ), T 0 = 0 → (∀ j, 0 ≤ T j) → ρ ≤ b →
      ∃ (q p : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℝ),
        (∀ j, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b, Motion (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) ∧ Goes (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ tube (T j) R (q j z) ⊆ B) ∧
          Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b) M₀ (q j) (p j) (M j) (c j) (A j)) ∧
        ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K B Ψ) →
          ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
            (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2) ∧
            ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
              ∃ G : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) ∧ c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  classical
  obtain ⟨R, R0, hR⟩ := hk.exists_cthickening_subset_open Uo within
  obtain ⟨c₀, E, K₀, c0, E0, K01, good⟩ := places_good Uo many o self sN hk₀ hk sub R0 hR even₀ wide
  refine ⟨R, Metric.cthickening R k, c₀, R0, hk.cthickening, hR, Metric.cthickening_subset_of_subset R sub, c0, fun P δ ε δ0 ε0 => ?_⟩
  obtain ⟨ρ, ρ0, hρ⟩ := fast_enough (P := P) E0 (show 0 < ε / 3 by positivity)
  refine ⟨ρ, ρ0, fun J T b T0 Tn hb => ?_⟩
  obtain ⟨ε₁, he⟩ : ∃ ε₁, ε₁ = ε / (3 * (J + 1)) := ⟨_, rfl⟩
  have e0 : 0 < ε₁ := by rw [he]; positivity
  have e1 : (J + 1) * ε₁ = ε / 3 := by rw [he]; field_simp
  obtain ⟨ρ', ρ0', hρ'⟩ := fast_enough (P := P) E0 e0
  obtain ⟨r, hr⟩ : ∃ r, r = max ρ ρ' := ⟨_, rfl⟩
  have rr : ρ ≤ r := by rw [hr]; exact le_max_left _ _
  have r0 : 0 < r := ρ0.trans_le rr
  have hr' : 3 * E * (P ^ 2 + 1) / ε₁ ≤ r ^ 2 := hρ'.trans (pow_le_pow_left₀ ρ0'.le (by rw [hr]; exact le_max_right _ _) 2)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → Set ((ι → ℝ) × (ι → ℝ)), Z = fun j => Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b := ⟨_, rfl⟩
  have cZ : ∀ j, IsCompact (Z j) := fun j => by rw [hZ]; exact near_lasts_compact Uo o self sN hk₀ hk sub within ρ0.le (Tn j)
  have ZN : ∀ j, Z j ⊆ Near C k₀ ρ δ := fun j => by rw [hZ]; exact inter_subset_left
  have wider : Near C k₀ ρ δ ⊆ Near C k₀ r δ := fun z hz => ⟨hz.1, hz.2.1.trans (pow_le_pow_left₀ ρ0.le rr 2), hz.2.2⟩
  have moves : ∀ j, ∀ z ∈ Z j, ∃ q p, Motion (total fun x => times (C x) (N x)) (T j) q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 (T j), q s ∈ k := fun j z hz => by
    rw [hZ] at hz
    obtain ⟨q, p, y, a, c, stays⟩ := hz.2
    exact ⟨q, p, y, a, c, fun s hs => (stays s hs).1⟩
  have first : ∀ z ∈ Near C k₀ ρ δ, z ∈ Z 0 := fun z hz => by
    rw [hZ]
    refine ⟨hz, ?_⟩
    rw [T0]
    exact lasts_zero _ (sub hz.1) ((near_norm hz).trans ((abs_of_pos ρ0).le.trans hb))
  choose q p M c A all be D D0 h using fun j => good r δ (T j) (Z j) r0 δ0 (Tn j) (cZ j) ((ZN j).trans wider) (moves j)
  obtain ⟨q₀, p₀, M', c', A', -, -, D', -, h'⟩ := good ρ δ (T 0) (Z 0) ρ0 δ0 (Tn 0) (cZ 0) (ZN 0) (moves 0)
  refine ⟨q, p, M, c, A, fun j => ?_, fun η η0 => ?_⟩
  · have a := all j
    have b := be j
    rw [hZ] at a b
    exact ⟨fun z hz => ⟨(a z hz).1, (a z hz).2.1, tube_near R0 (a z hz).2.2⟩, b⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, L = fun j => max (3 * E * (1 + r ^ 2) ^ 2 / (δ ^ 2 * ε₁)) (3 * D j / (η ^ 2 * ε₁)) := ⟨_, rfl⟩
  have L0 : ∀ j, 0 ≤ L j := fun j => by rw [hL]; exact (by positivity : (0 : ℝ) ≤ _).trans (le_max_left _ _)
  have below : ∀ j ≤ J, L j ≤ ∑ i ∈ Finset.range (J + 1), L i := fun j hj => Finset.single_le_sum (fun i _ => L0 i) (Finset.mem_range.mpr (by omega))
  refine ⟨max K₀ (max (max (3 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * (ε / 3))) (3 * D' / (1 ^ 2 * (ε / 3)))) (∑ i ∈ Finset.range (J + 1), L i)), K01.trans (le_max_left _ _), fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀ => ?_⟩
  have k1 := (le_max_left _ _).trans hK
  have k2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K1 : 1 ≤ K := K01.trans k1
  have rK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  have I0 : 0 ≤ ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  obtain ⟨s₁, s₂⟩ := h' K k1 Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ (1 * √K) (by positivity)
  have le := parts_small (P := P) E0 (show 0 < ε / 3 by positivity) one_pos δ0 ρ0 hρ K1 k2 I0
  have step : ∀ j ≤ J, ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, start K R a₀ b₀ x ∈ Z j ∧ ¬Schrodinger (fun s => ∑ y, N y (q j (start K R a₀ b₀ x) s) • (C y).energy (q j (start K R a₀ b₀ x) s)) (T j) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R a₀ b₀ x))) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε₁ * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    intro j hj S hS
    have t := (h j K k1 Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ (η * √K) (by positivity)).1 S fun x hx => ⟨(ZN j (hS x hx).1).1, fun _ => (hS x hx).1, fun a => (hS x hx).2 (by rw [mul_div_cancel_right₀ _ rK.ne'] at a; exact a.2)⟩
    exact t.trans (parts_small E0 e0 η0 δ0 r0 hr' K1 (by have := (below j hj).trans k3; rw [hL] at this; exact this) I0)
  have bad : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε / 3 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    intro S hS
    refine (cover_sum (fun x => by unfold heft; positivity) (fun j x => start K R a₀ b₀ x ∈ Z j ∧ ¬Schrodinger (fun s => ∑ y, N y (q j (start K R a₀ b₀ x) s) • (C y).energy (q j (start K R a₀ b₀ x) s)) (T j) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R a₀ b₀ x))) (fun x hx => ?_) fun j hj S' hS' => step j hj S' fun x hx => (hS' x hx).2).trans_eq (by rw [← mul_assoc, e1])
    obtain ⟨near, no⟩ := hS x hx
    have i := first _ near
    rw [hZ] at i ⊢
    obtain ⟨j, hj, l, top⟩ := largest (fun j => start K R a₀ b₀ x ∈ Lasts (total fun x => times (C x) (N x)) (T j) k b) J i.2
    exact ⟨j, hj, ⟨near, l⟩, fun a => no ⟨near, j, hj, l, a, top⟩⟩
  refine ⟨fun S hS => ?_, fun Q cQ inside => ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not S fun x => start K R a₀ b₀ x ∈ Near C k₀ ρ δ]
    have a := bad (S.filter fun x => start K R a₀ b₀ x ∈ Near C k₀ ρ δ) fun x hx => ⟨(Finset.mem_filter.mp hx).2, (hS x (Finset.mem_filter.mp hx).1).2⟩
    have b := (s₁ (S.filter fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ) fun x hx => ⟨(hS x (Finset.mem_filter.mp hx).1).1, fun i => first _ i, fun a => (Finset.mem_filter.mp hx).2 (ZN 0 a.1)⟩).trans le
    linarith [mul_nonneg ε0.le I0]
  · obtain ⟨G, V, hG, hV, sum⟩ := s₂ Q cQ inside
    have none : V = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => (hV x hx).2 (first _ (hV x hx).1)
    rw [none, Finset.sum_empty, add_zero] at sum
    refine ⟨G.filter fun x => Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x), fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
    have a := bad (G.filter fun x => ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) fun x hx => ⟨ZN 0 (hG x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
    rw [← Finset.sum_filter_add_sum_filter_not G fun x => Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)] at sum
    linarith [mul_nonneg ε0.le I0]

#print axioms lasts_zero
#print axioms near_norm
#print axioms largest
#print axioms cover_sum
#print axioms near_lasts_compact
#print axioms parts_small
#print axioms fast_enough
#print axioms most_steps
end Wholeway
