import Allthrough

/- **Nearly all of each state is followed until its histories leave, and how long they last does not depend on the other matter.**

`Allthrough.all_way` shows that nearly all of each state of a universe with one size consists of starts that tell time until their history leaves a range of sizes, and that these histories last at least a time `t₀ > 0`. There `t₀` was chosen after the other matter: after the space `W` of its states and after its energy `E`. In the proof it came from the bound `ρ` on the momenta of the good starts, and `ρ` was made from a number of `Mostgood.places_good` that is chosen after `E`.

**What is proved.** The histories themselves do not depend on `E` at all: Hamilton's equations contain only the metric and the potential (`same_histories`). The part of a state with momenta above `ρ` is bounded by the slopes of the state alone, with a number that is chosen before the equation (`Fast`); only the part off Hamilton's rule needs the equation, and it is small for large `K` whatever `ρ` is. So `ρ` can be chosen before `E` (`steps`, `follow`), and with it the least time `t₀` (`all_way`). The order of the choices is now: the universe, then the room `R`, then two numbers `c₀` and `C` about packets, then `δ` and `ε`, then `t₀`, then the space `W` of the other matter and its energy `E`, then the step `τ`, the packets, `η`, and the least `K`. `W` can be any space for which the two numbers are right (`Missed`, `Fast`); every space has such numbers (`missed`, `fast`). `slow_steps` is the part of `Wholeway.most_steps` that needs the equation, for any `ρ`.

**What this does not show.** It is not shown here that the same two numbers `c₀` and `C` are right for all spaces `W`; `Longclock` shows it for the spaces of a clock with any number of levels beside a fixed rest. How large `K` has to be depends on `W` and `E`. The estimate of the state (`near`) is a hypothesis here, with a number `L` that has to be the same for all `E`; `Longwide.wide` gives it. All limits of `Allthrough` stay. -/
namespace Longway
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Familypackets Mostof Mostgood Mostgravity Moststates Anygoes Everyfield Wholeway Fieldway Fieldhistories Allthrough

universe u

section numbers
variable {ι : Type*} [Fintype ι]

/-- **Nothing is missed, with the numbers `c` and `K₁`.** This is what `Manytones.nothing_missed` says of the states with values in `W`: for `K ≥ K₁`, what the packets at all momenta of the grid and at the places of the grid near a closed and bounded set say, squared and added up, is at least `c` times the whole of the state on this set. -/
def Missed (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (M₀ : ι → ι → ℂ) (R c K₁ : ℝ) : Prop :=
  ∀ K, K₁ ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ (a₀ k₀ : ι → ℝ) (Q : Set (ι → ℝ)), IsCompact Q → ∀ F : Finset (ι → ℤ),
    (∀ m : ι → ℤ, (∃ q ∈ Q, far (q - spot K a₀ m) ≤ Fintype.card ι / K) → m ∈ F) →
      (∀ m, Summable fun n : ι → ℤ => ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2) ∧
        c * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ m ∈ F, ∑' n : ι → ℤ, ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2

/-- For every space `W` there are numbers with `Missed`. -/
theorem missed {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (M₀ : ι → ι → ℂ) {R : ℝ} (R0 : 0 < R) : ∃ c K₁, 0 < c ∧ 1 ≤ K₁ ∧ Missed W M₀ R c K₁ := Manytones.nothing_missed M₀ R0

variable [DecidableEq ι]

/-- **The large momenta, with the number `C`.** This is what `Wholeweight.fast_starts` says of the states with values in `W`: the squares of the momenta times the squares of the answers, added up over finitely many starts of the grid whose balls lie in `B`, are at most `C` times the slopes of the state (each with one factor `1 / K`) and `1 / K` times the state. -/
def Fast (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (M₀ : ι → ι → ℂ) (R C : ℝ) : Prop :=
  ∀ K, 1 ≤ K → ∀ (U : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), IsOpen U → Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) →
    ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → B ⊆ U → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) B) → (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) →
      ∑ z ∈ F, (∑ i, push K R k₀ z.2 i ^ 2) * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * ((∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2)

/-- For every space `W` there is a number with `Fast`. -/
theorem fast {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {R : ℝ} (R0 : 0 < R) : ∃ C, 0 ≤ C ∧ Fast W M₀ R C := Wholeweight.fast_starts pos even R0
end numbers

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {X : Type*} [Fintype X]

/-- **The starts with small momenta that are not followed to the end.** The laws, the region and the steps are as in `Wholeway.most_steps`, and `ρ` is any positive number. All starts with places in `k₀` and momenta of at most `ρ` that are not followed to the end have together at most the share `ε` of the state, if `K` is large. How large depends on the laws and on `ρ`. -/
theorem slow_steps [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    (P : ℝ) {δ ε ρ : ℝ} (δ0 : 0 < δ) (ε0 : 0 < ε) (ρ0 : 0 < ρ) (J : ℕ) {T : ℕ → ℝ} {b : ℝ} (T0 : T 0 = 0) (Tn : ∀ j, 0 ≤ T j) (hb : ρ ≤ b) :
    ∃ (q p : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℝ),
      (∀ j, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b, Motion (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) ∧ Goes (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ tube (T j) R (q j z) ⊆ Metric.cthickening R k) ∧
        Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b) M₀ (q j) (p j) (M j) (c j) (A j)) ∧
      ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K (Metric.cthickening R k) Ψ) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
          ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2 ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) →
            ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  obtain ⟨c₀, E, K₀, -, E0, K01, good⟩ := places_good Uo many o self sN hk₀ hk sub R0 room even₀ wide
  obtain ⟨ε₁, he⟩ : ∃ ε₁, ε₁ = ε / (J + 2) := ⟨_, rfl⟩
  have e0 : 0 < ε₁ := by rw [he]; positivity
  have e1 : (J + 1) * ε₁ + ε₁ = ε := by rw [he]; field_simp; ring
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
  refine ⟨q, p, M, c, A, fun j => ?_, fun η η0 => ?_⟩
  · have a := all j
    have b := be j
    rw [hZ] at a b
    exact ⟨fun z hz => ⟨(a z hz).1, (a z hz).2.1, tube_near R0 (a z hz).2.2⟩, b⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, L = fun j => max (3 * E * (1 + r ^ 2) ^ 2 / (δ ^ 2 * ε₁)) (3 * D j / (η ^ 2 * ε₁)) := ⟨_, rfl⟩
  have L0 : ∀ j, 0 ≤ L j := fun j => by rw [hL]; exact (by positivity : (0 : ℝ) ≤ _).trans (le_max_left _ _)
  have below : ∀ j ≤ J, L j ≤ ∑ i ∈ Finset.range (J + 1), L i := fun j hj => Finset.single_le_sum (fun i _ => L0 i) (Finset.mem_range.mpr (by omega))
  refine ⟨max K₀ (∑ i ∈ Finset.range (J + 1), L i), K01.trans (le_max_left _ _), fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀ S hS => ?_⟩
  have k1 := (le_max_left _ _).trans hK
  have k3 := (le_max_right _ _).trans hK
  have K1 : 1 ≤ K := K01.trans k1
  have rK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  have I0 : 0 ≤ ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  have large : ∀ j ≤ J, max (3 * E * (1 + r ^ 2) ^ 2 / (δ ^ 2 * ε₁)) (3 * D j / (η ^ 2 * ε₁)) ≤ K := fun j hj => by
    have := (below j hj).trans k3
    rw [hL] at this
    exact this
  have step : ∀ j ≤ J, ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, start K R a₀ b₀ x ∈ Z j ∧ ¬Schrodinger (fun s => ∑ y, N y (q j (start K R a₀ b₀ x) s) • (C y).energy (q j (start K R a₀ b₀ x) s)) (T j) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R a₀ b₀ x))) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε₁ * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    intro j hj S hS
    have t := (h j K k1 Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ (η * √K) (by positivity)).1 S fun x hx => ⟨(ZN j (hS x hx).1).1, fun _ => (hS x hx).1, fun a => (hS x hx).2 (by rw [mul_div_cancel_right₀ _ rK.ne'] at a; exact a.2)⟩
    exact t.trans (parts_small E0 e0 η0 δ0 r0 hr' K1 (large j hj) I0)
  have off : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ start K R a₀ b₀ x ∉ Near C k₀ r δ) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε₁ * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    intro S hS
    have t := (h 0 K k1 Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ (η * √K) (by positivity)).1 S fun x hx => ⟨(hS x hx).1, fun a => absurd a (hS x hx).2, fun a => (hS x hx).2 (wider (ZN 0 a.1))⟩
    exact t.trans (parts_small E0 e0 η0 δ0 r0 hr' K1 (large 0 (Nat.zero_le J)) I0)
  have bad : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ (J + 1) * (ε₁ * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2) := by
    intro S hS
    refine cover_sum (fun x => by unfold heft; positivity) (fun j x => start K R a₀ b₀ x ∈ Z j ∧ ¬Schrodinger (fun s => ∑ y, N y (q j (start K R a₀ b₀ x) s) • (C y).energy (q j (start K R a₀ b₀ x) s)) (T j) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R a₀ b₀ x))) (fun x hx => ?_) fun j hj S' hS' => step j hj S' fun x hx => (hS' x hx).2
    obtain ⟨near, no⟩ := hS x hx
    have i := first _ near
    rw [hZ] at i ⊢
    obtain ⟨j, hj, l, top⟩ := largest (fun j => start K R a₀ b₀ x ∈ Lasts (total fun x => times (C x) (N x)) (T j) k b) J i.2
    exact ⟨j, hj, ⟨near, l⟩, fun a => no ⟨near, j, hj, l, a, top⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not S fun x => start K R a₀ b₀ x ∈ Near C k₀ ρ δ]
  have a := bad (S.filter fun x => start K R a₀ b₀ x ∈ Near C k₀ ρ δ) fun x hx => ⟨(Finset.mem_filter.mp hx).2, (hS x (Finset.mem_filter.mp hx).1).2.2⟩
  have b' := off (S.filter fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ) fun x hx => by
    obtain ⟨hx, no⟩ := Finset.mem_filter.mp hx
    obtain ⟨pl, mo, -⟩ := hS x hx
    exact ⟨pl, fun a => no ⟨pl, mo, a.2.2⟩⟩
  rw [← e1, add_mul, mul_assoc]
  exact add_le_add a b'

/-- **Nearly all of a state is followed to the end, with a bound on the momenta that is chosen before the laws.** This is `Wholeway.most_steps` with the order of the choices changed. The room `R` around the region and the numbers `c₀`, `K₁`, `C₁` of `Missed` and `Fast` are given. Then `ρ` can be any number with `2 C₁ (P² + 1) / ε ≤ ρ²`, and it is right for all laws: the starts with places in `k₀` that are not followed to the end, with momenta of any size, have together at most the share `ε` of the state, and the starts that are followed have at least the part `c₀` of it, up to `ε`. Only the least `K` depends on the laws. The state has to be continuous everywhere. -/
theorem steps [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {c₀ K₁ C₁ : ℝ} (C₁0 : 0 ≤ C₁) (all : Missed W M₀ R c₀ K₁) (fast : Fast W M₀ R C₁) {P δ ε ρ : ℝ} (δ0 : 0 < δ) (ε0 : 0 < ε) (ρ0 : 0 < ρ) (hρ : 2 * C₁ * (P ^ 2 + 1) / ε ≤ ρ ^ 2)
    {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    (J : ℕ) {T : ℕ → ℝ} {b : ℝ} (T0 : T 0 = 0) (Tn : ∀ j, 0 ≤ T j) (hb : ρ ≤ b) :
    ∃ (q p : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℝ),
      (∀ j, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b, Motion (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) ∧ Goes (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ tube (T j) R (q j z) ⊆ Metric.cthickening R k) ∧
        Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b) M₀ (q j) (p j) (M j) (c j) (A j)) ∧
      ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K (Metric.cthickening R k) Ψ) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
          (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2) ∧
          ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
            ∃ G : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) ∧ c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  obtain ⟨q, p, M, c, A, fam, h⟩ := slow_steps Uo many o self sN hk₀ hk sub within R0 room even₀ wide P δ0 (half_pos ε0) ρ0 J T0 Tn hb
  refine ⟨q, p, M, c, A, fam, fun η η0 => ?_⟩
  obtain ⟨K₀, K01, h⟩ := h η η0
  refine ⟨max K₀ K₁, K01.trans (le_max_left _ _), fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀ => ?_⟩
  have K1 : 1 ≤ K := K01.trans ((le_max_left _ _).trans hK)
  have K0 : 0 < K := by linarith
  have slowS := h K ((le_max_left _ _).trans hK) Ψ Ψ₁ cΨ.continuousOn cΨ₁ slope ob hP a₀ b₀
  have k₀B : Metric.cthickening R k₀ ⊆ Metric.cthickening R k := Metric.cthickening_subset_of_subset R sub
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have iB : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (Metric.cthickening R k) := cn.continuousOn.integrableOn_compact hk.cthickening
  have iB₀ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (Metric.cthickening R k₀) := cn.continuousOn.integrableOn_compact hk₀.cthickening
  have iB₁ : ∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) (Metric.cthickening R k₀) := fun i => (((cΨ₁ i).mono (k₀B.trans room)).norm.pow 2).integrableOn_compact hk₀.cthickening
  have grow : ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 ≤ ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := setIntegral_mono_set iB (Filter.Eventually.of_forall fun q => by positivity) k₀B.eventuallyLE
  have I0 : 0 ≤ ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  have quick : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ρ ^ 2 < ∑ i, push K R b₀ x.2 i ^ 2) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε / 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    intro S hS
    have f := fast K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ b₀ S (Metric.cthickening R k₀) hk₀.cthickening.measurableSet (k₀B.trans room) iB₀ iB₁ fun z hz => Wholeweight.ball_near R0 (hS z hz).1
    have ρ2 : 0 < ρ ^ 2 := by positivity
    have low : ρ ^ 2 * ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ∑ z ∈ S, (∑ i, push K R b₀ z.2 i ^ 2) * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R b₀ z.2) []‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hS z hz).2.le (sq_nonneg _)
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 := ⟨_, rfl⟩
    rw [← hI] at hP grow I0 f
    have h1 : 2 * C₁ * (P ^ 2 + 1) ≤ ρ ^ 2 * ε := (div_le_iff₀ ε0).mp hρ
    have h3 : K⁻¹ * I ≤ 1 * I := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ K1) I0
    have up : C₁ * ((∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + K⁻¹ * I) ≤ ρ ^ 2 * (ε / 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2) :=
      calc _ ≤ C₁ * ((P ^ 2 + 1) * I) := mul_le_mul_of_nonneg_left (by linarith) C₁0
        _ = C₁ * (P ^ 2 + 1) * I := by ring
        _ ≤ ρ ^ 2 * ε / 2 * I := mul_le_mul_of_nonneg_right (by linarith) I0
        _ ≤ ρ ^ 2 * ε / 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := mul_le_mul_of_nonneg_left grow (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left (low.trans (f.trans up)) ρ2
  have few : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    intro S hS
    rw [← Finset.sum_filter_add_sum_filter_not S fun x => ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2]
    have a := slowS (S.filter fun x => ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2) fun x hx => ⟨(hS x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2, (hS x (Finset.mem_filter.mp hx).1).2⟩
    have b' := quick (S.filter fun x => ¬∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2) fun x hx => ⟨(hS x (Finset.mem_filter.mp hx).1).1, not_le.mp (Finset.mem_filter.mp hx).2⟩
    linarith
  refine ⟨few, fun Q cQ inside => ?_⟩
  have finite := Manytones.places_few hk₀.isBounded K0 a₀
  obtain ⟨sum, whole⟩ := all K ((le_max_right _ _).trans hK) Ψ cΨ a₀ b₀ Q cQ finite.toFinset fun m ⟨u, hu, hm⟩ => finite.mem_toFinset.mpr (inside u hu _ hm)
  have slow := Wholeweight.slow_few K0 R0 b₀ ρ0.le
  obtain ⟨u, hu⟩ : ∃ u : (ι → ℤ) × (ι → ℤ) → ℝ, u = fun x => heft K R M₀ Ψ (start K R a₀ b₀ x) := ⟨_, rfl⟩
  have u0 : ∀ x, 0 ≤ u x := fun x => by rw [hu]; unfold heft; positivity
  obtain ⟨Fo, hFo⟩ : ∃ Fo : (ι → ℤ) × (ι → ℤ) → Prop, Fo = fun x => Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (finite.toFinset ×ˢ slow.toFinset).filter Fo := ⟨_, rfl⟩
  have inG : ∀ x ∈ G, Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x) := fun x hx => by
    rw [hG] at hx
    have := (Finset.mem_filter.mp hx).2
    rw [hFo] at this
    exact this
  refine ⟨G, inG, ?_⟩
  have part : ∀ T' : Finset (ι → ℤ), ∑ n ∈ T', ∑ m ∈ finite.toFinset, u (m, n) ≤ ∑ x ∈ G, u x + ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := fun T' => by
    rw [Finset.sum_comm, ← Finset.sum_product, ← Finset.sum_filter_add_sum_filter_not (finite.toFinset ×ˢ T') Fo]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => u0 x) ?_
    · obtain ⟨hx, fo⟩ := Finset.mem_filter.mp hx
      rw [hG]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hx).1, slow.mem_toFinset.mpr ?_⟩, fo⟩
      rw [hFo] at fo
      exact fo.1.2.1
    · have := few ((finite.toFinset ×ˢ T').filter fun x => ¬Fo x) fun x hx => ⟨finite.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1, by have := (Finset.mem_filter.mp hx).2; rw [hFo] at this; exact this⟩
      rw [hu]
      exact this
  have e : ∑ m ∈ finite.toFinset, ∑' n : ι → ℤ, ‖begun K R M₀ Ψ (spot K a₀ m) (push K R b₀ n) []‖ ^ 2 = ∑' n : ι → ℤ, ∑ m ∈ finite.toFinset, u (m, n) := by
    rw [hu]
    exact (Summable.tsum_finsetSum fun m _ => sum m).symm
  have bound : ∑' n : ι → ℤ, ∑ m ∈ finite.toFinset, u (m, n) ≤ ∑ x ∈ G, u x + ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    have s : Summable fun n : ι → ℤ => ∑ m ∈ finite.toFinset, u (m, n) := by rw [hu]; exact summable_sum fun m _ => sum m
    exact s.tsum_le_of_sum_le part
  have := whole.trans (e.trans_le bound)
  rw [hu] at this
  exact this
end general

variable {n : ℕ}

/-- **The histories do not depend on the other matter.** Hamilton's equations of the universe contain the metric, the potential and the lapse, and not the energy of the other matter. So a history for one energy `E` is a history for every other energy `E'`, also of matter with other states. -/
theorem same_histories {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] (V N : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (E' : (Fin (n + 1) → ℝ) → W' →L[ℂ] W') {t : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} :
    Motion (timed V E N) t q p ↔ Motion (timed V E' N) t q p :=
  ⟨fun y => ⟨y.goes, y.pushed⟩, fun y => ⟨y.goes, y.pushed⟩⟩

/-- **Nearly all of each state tells time until its history leaves the region, with a bound on the momenta that does not depend on the other matter.** This is `Fieldway.follow` with the order of the choices changed. The room `R` is chosen first. For numbers `c₀` and `C₁` and for each `δ` and `ε`, the bound `ρ` for the momenta of the good starts is chosen before the space `W` of the other matter and its energy `E`. `W` can be any space for which `c₀` and `C₁` are right (`Missed`, `Fast`). The estimate of the state has the same number `L` for all `E`. -/
theorem follow {V : (Fin (n + 1) → ℝ) → ℝ} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sN : ContDiff ℝ (m + 3 : ℕ) N)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r' r₂ L : ℝ} (a₁ : α < α₁) (a₂ : α₁ ≤ α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ ≤ β₁) (b₁ : β₁ < β) (rr : r + 1 ≤ r') (rr' : r' < r₂) (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R, 0 < R ∧ ∀ c₀ C₁ : ℝ, 0 < c₀ → 0 ≤ C₁ → ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (K₁ : ℝ), Missed W M₀ R c₀ K₁ → Fast W M₀ R C₁ →
      ∀ (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W), ContDiff ℝ (m + 1 : ℕ) E → (∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ) →
      ∀ (Kₑ : ℝ) (State : ℝ → ((Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → Prop),
      (∀ K Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → Solves univ K metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E Ψ Ψ₁ Ψ₂) →
      (∀ K, Kₑ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) →
      ∀ (J : ℕ) (T : ℕ → ℝ) (b : ℝ), T 0 = 0 → (∀ j, 0 ≤ T j) → ρ ≤ b → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  have sub : (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₁ β₁ r' := fun q hq => ⟨⟨a₂.trans hq.1.1, hq.1.2.trans b₂⟩, fun x => (hq.2 x).trans rr⟩
  have within : (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ)) ⊆ room α β r₂ := fun q hq => ⟨⟨a₁.trans_le hq.1.1, hq.1.2.trans_lt b₁⟩, fun x => (hq.2 x).trans_lt rr'⟩
  obtain ⟨R, R0, BU⟩ := (box_compact α₁ β₁ r').exists_cthickening_subset_open (room_open α β r₂) within
  have cB : IsCompact (Metric.cthickening R (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ))) := (box_compact α₁ β₁ r').cthickening
  have near' : Metric.cthickening R (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ Metric.cthickening R (box α₁ β₁ r') := Metric.cthickening_subset_of_subset R sub
  refine ⟨R, R0, fun c₀ C₁ c0 C₁0 δ ε δ0 ε0 => ?_⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε * c₀ / ((1 + ε) * (L + 1)) := ⟨_, rfl⟩
  have e0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨ρ, hρ'⟩ : ∃ ρ, ρ = √(2 * C₁ * (√L ^ 2 + 1) / ε' + 1) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ']; positivity
  have hρ : 2 * C₁ * (√L ^ 2 + 1) / ε' ≤ ρ ^ 2 := by
    have pos : (0 : ℝ) ≤ 2 * C₁ * (√L ^ 2 + 1) / ε' + 1 := by positivity
    rw [hρ', Real.sq_sqrt pos]
    linarith
  refine ⟨ρ, ρ0, fun W _ _ _ K₁ hm hf E sE self Kₑ State solves near J T b T0 Tn hb => ?_⟩
  obtain ⟨q, p, M, c, A, fam, h⟩ := steps (X := Unit) (room_open α β r₂) (box_compact α₂ β₂ (r + 1)) (box_compact α₁ β₁ r') sub within R0 BU even₀ wide C₁0 hm hf (P := √L) δ0 e0 ρ0 hρ (n := m) (by simpa using many) (C := fun _ : Unit => law V E) (fun _ => weak_smooth (room_open α β r₂) (law_fine sV sE _)) (fun _ q _ u v => self q u v) (N := fun _ => N) (fun _ => sN.contDiffOn) J T0 Tn hb
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  obtain ⟨g, hg⟩ : ∃ g, g = min (min (α₃ - α₂) (β₂ - β₃)) 1 := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact lt_min (lt_min (by linarith) (by linarith)) one_pos
  have g1 : g ≤ α₃ - α₂ := by rw [hg]; exact (min_le_left _ _).trans (min_le_left _ _)
  have g2 : g ≤ β₂ - β₃ := by rw [hg]; exact (min_le_left _ _).trans (min_le_right _ _)
  have g3 : g ≤ 1 := by rw [hg]; exact min_le_right _ _
  refine ⟨max K₀ (max Kₑ ((n + 1) / g ^ 2)), K1.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ st a₀ b₀ => ?_⟩
  have hK₀ : K₀ ≤ K := (le_max_left _ _).trans hK
  have hKₑ : Kₑ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKg : (n + 1) / g ^ 2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0 : 0 < K := by linarith
  have so := solves K Ψ Ψ₁ Ψ₂ st
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  obtain ⟨hP, hΛ⟩ := both_conditions a₃ b₃ L0 (BU.trans (room_box α β r₂)) near' cΨ cΨ₁ (near K hKₑ Ψ Ψ₁ Ψ₂ st)
  have ob : Obeys (law V E) K (Metric.cthickening R (box α₁ β₁ r')) Ψ := strong_weak isOpen_univ cB (subset_univ _) (law_fine (m := m) sV sE univ).fit so
  obtain ⟨h₁, h₂⟩ := h K hK₀ Ψ Ψ₁ cΨ (fun i => (cΨ₁ i).continuousOn) (fun i q _ => so.slope i q (mem_univ q)) (fun _ => ob) hP a₀ b₀
  have is : ∀ z, Followed (fun _ : Unit => law V E) (fun _ => N) (box α₂ β₂ (r + 1)) (box α₁ β₁ r') ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) z → Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ z := fun z ⟨near, j, hj, lasts, follows, top⟩ => by
    obtain ⟨mo, go, tu⟩ := (fam j).1 z ⟨near, lasts⟩
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := (fam j).2 z ⟨near, lasts⟩
    simp only [Fintype.sum_unique] at follows
    exact ⟨near.2.1, j, hj, ⟨near.1, by rw [← law_ham V E]; exact near.2.2 (), mo, ⟨e₁, e₂⟩, tu.trans (BU.trans fun _ h => h.1), go, ⟨e₃, e₄, e₅⟩, follows⟩, lasts, top⟩
  obtain ⟨G, hG, sum⟩ := h₂ (box α₃ β₃ r) (box_compact _ _ _) (spots_inside g0 g1 g2 g3 K0 hKg)
  have q0 : 0 ≤ ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  rw [hε'] at h₁ sum
  exact ⟨G, fun x hx => is _ (hG x hx), (Mostgravity.shares (f := 0) c0 ε0 L0 q0 hΛ (by simpa using h₁ ∅ (by simp)) sum).1,
    fun F hF => (Mostgravity.shares c0 ε0 L0 q0 hΛ (h₁ F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b)⟩) sum).2⟩

/-- **Nearly all of each state tells time all the way, and the least time of the histories does not depend on the other matter.** This is `Allthrough.all_way` with the order of the choices changed: the least time `t₀ > 0` for which the good histories last is chosen before the space `W` of the other matter and its energy `E`. It depends on the potential, the lapse, the ranges of sizes, `δ`, `ε`, on the number `L` of the estimate of the state, and on the numbers `c₀` and `C` of `Missed` and `Fast`. -/
theorem all_way {V : (Fin (n + 1) → ℝ) → ℝ} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sN : ContDiff ℝ (m + 3 : ℕ) N)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r₂ L v C₁ C₂ : ℝ} (a₁ : α < α₁) (a₂ : α₁ < α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (w : α₃ ≤ β₃) (rr : r + 1 + (β₁ - α₁) + 1 < r₂) (tame : Tame V N α₁ β₁ v C₁ C₂) (v0 : 0 < v) (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R, 0 < R ∧ ∀ c₀ C : ℝ, 0 < c₀ → 0 ≤ C → ∀ δ ε : ℝ, 0 < δ → C₂ * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (K₁ : ℝ), Missed W M₀ R c₀ K₁ → Fast W M₀ R C →
      ∀ (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W), ContDiff ℝ (m + 1 : ℕ) E → (∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ) →
      ∀ (Kₑ : ℝ) (State : ℝ → ((Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → Prop),
      (∀ K Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → Solves univ K metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E Ψ Ψ₁ Ψ₂) →
      (∀ K, Kₑ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) →
      ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  have αβ : α₁ ≤ β₁ := by linarith
  obtain ⟨R, R0, h⟩ := follow (r := r) (r' := r + 1 + (β₁ - α₁) + 1) (r₂ := r₂) (L := L) many sV sN a₁ a₂.le a₃ b₃ b₂.le b₁ (by linarith) rr L0 even₀ wide
  refine ⟨R, R0, fun c₀ C c0 Cp δ ε δ0 few ε0 => ?_⟩
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  obtain ⟨ρ, ρ0, h⟩ := h c₀ C c0 Cp δ ε δ0 ε0
  obtain ⟨b, hb⟩ : ∃ b, b = most α₁ β₁ v C₁ C₂ ρ δ + 1 := ⟨_, rfl⟩
  have b0 : 0 < b := by
    have : 0 ≤ most α₁ β₁ v C₁ C₂ ρ δ := mul_nonneg ρ0.le (Real.exp_pos _).le
    linarith
  have n0 : 0 < N fun _ => α₁ := tame.pos _ ⟨le_rfl, αβ⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = min (α₂ - α₁) (β₁ - β₂) / (C₂ * N (fun _ => α₁) * b) := ⟨_, rfl⟩
  refine ⟨t₀, by rw [ht₀]; exact div_pos (lt_min (by linarith) (by linarith)) (by positivity), fun W _ _ _ K₁ hm hf E sE self Kₑ State solves near τ τ0 => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt ((β₁ - α₁) / least N α₁ v C₂ δ / τ)
  rw [div_lt_iff₀ τ0] at hJ
  obtain ⟨q, p, M, c, A, h⟩ := h W K₁ hm hf E sE self Kₑ State solves near J (fun j => j * τ) (max ρ b) (by simp) (fun j => by positivity) (le_max_left _ _)
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ st a₀ b₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := h K hK Ψ Ψ₁ Ψ₂ st a₀ b₀
  have is : ∀ z, Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1)) M₀ ρ δ (max ρ b) R η J (fun j => j * τ) q p M c A K Ψ z → Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ z := fun z ⟨near, j, hj, tells, lasts, top⟩ => by
    obtain ⟨t, t0, t1, q', p', y, q0, p0, stays, leaves⟩ := reaches sV sE sN tame v0 few ρ0.le (z := z) ⟨⟨⟨a₂.le.trans tells.place.1.1, tells.place.1.2.trans b₂.le⟩, tells.place.2⟩, near, tells.rule⟩
    obtain ⟨q₂, p₂, y₂, q₂0, p₂0, stays₂⟩ := lasts
    have le : j * τ ≤ t := last sV sE sN tame.pos t0 y leaves y₂ (by rw [q₂0, q0]) (by rw [p₂0, p0]) fun s hs => (stays₂ s hs).1.1
    have jJ : j < J := by
      refine lt_of_le_of_ne hj fun e => ?_
      rw [e] at le
      linarith
    have lt : t < (j + 1) * τ := by
      by_contra no
      push_neg at no
      refine top jJ ⟨q', p', ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans ?_⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans ?_⟩⟩, q0, p0, fun s hs => ?_⟩
      · push_cast; exact no
      · push_cast; exact no
      · obtain ⟨a, a'⟩ := stays s ⟨hs.1, hs.2.trans (by push_cast; exact no)⟩
        exact ⟨a, a'.trans (by rw [← hb]; exact le_max_right _ _)⟩
    have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
    refine ⟨t, q', p', y, q0, p0, fun s hs => (stays s hs).1.1, leaves, ht₀.le.trans (long sV sE sN tame C0 b0 t0 y (fun s hs => ⟨(stays s hs).1.1, (stays s hs).2.trans hb.ge⟩) q0 leaves tells.place.1), j, le, lt, tells, fun s hs => ?_⟩
    exact (motion_one o tells.history ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans le⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans le⟩⟩ (by rw [tells.start.1, q0]) (by rw [tells.start.2, p0]) s hs).1
  exact ⟨G, fun x hx => is _ (hG x hx), sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b)⟩⟩

#print axioms missed
#print axioms fast
#print axioms slow_steps
#print axioms steps
#print axioms same_histories
#print axioms follow
#print axioms all_way

end Longway
