import Everyfield

/- **Nearly all of a state is followed until just before each history leaves a region.**

`Mostgood.most_always` shows for a given time `T` that nearly all of a state follows Schrödinger's equation for this time, except for the starts whose history leaves the region before. How long a history stays in the region depends on its start, so no single time `T` is right for all of them.

**What is proved.** Here the time is cut into steps `T 0 = 0, T 1, …, T J`. Each start is followed up to the last step for which its history still stays in the region `k` with momenta of at most `b` (`Followed`). All starts in `k₀` that are not followed like this have together at most the share `ε` of the state, and the starts that are have at least a fixed part of it (`most_steps`). The state is any state that obeys the equation and has bounded momenta near `k₀`.

**What this does not show.** For each step there is its own family of packets. The number of steps is finite and is chosen before the large number `K`; more steps or longer ones need a larger `K`. What happens after the last step is not said. -/
namespace Wholeway
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Mostof Mostgood Mostgravity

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

/-- **Nearly all of a state is followed to the end.** As `Mostgood.most_always`, but the time is not the same for all starts: each one is followed in steps as long as its history lasts in `k` with momenta of at most `b`. All starts with places in `k₀` that are not followed to the end have together at most the share `ε` of the state on `B`. -/
theorem most_steps [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ (P δ ε : ℝ) (J : ℕ), 0 < δ → 0 < ε → ∃ ρ, ∀ (T : ℕ → ℝ) (b : ℝ), T 0 = 0 → (∀ j, 0 ≤ T j) → |ρ| ≤ b →
      ∃ (q p : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℝ),
        (∀ j, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b, Motion (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) ∧ Goes (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ tube (T j) R (q j z) ⊆ B) ∧
          Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b) M₀ (q j) (p j) (M j) (c j) (A j)) ∧
        ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K B Ψ) →
          ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
            (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2) ∧
            ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
              ∃ G : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) ∧ c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  classical
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, h⟩ := most_always Uo many o self sN hk₀ hk sub within even₀ wide
  refine ⟨R, B, c₀, R0, cB, BU, room, c0, fun P δ ε J δ0 ε0 => ?_⟩
  obtain ⟨ε₁, he⟩ : ∃ ε₁, ε₁ = ε / (J + 2) := ⟨_, rfl⟩
  have e0 : 0 < ε₁ := by rw [he]; positivity
  have e1 : (J + 1) * ε₁ + ε₁ = ε := by rw [he]; field_simp; ring
  obtain ⟨ρ, h⟩ := h P δ ε₁ δ0 e0
  refine ⟨ρ, fun T b T0 Tn hb => ?_⟩
  choose q p M c A fam be h using fun j => h (T j) b (Tn j)
  refine ⟨q, p, M, c, A, fun j => ⟨fam j, be j⟩, fun η η0 => ?_⟩
  choose K₀ K01 h using fun j => h j η η0
  have below : ∀ j ≤ J, K₀ j ≤ ∑ i ∈ Finset.range (J + 1), K₀ i := fun j hj => Finset.single_le_sum (fun i _ => by linarith [K01 i]) (Finset.mem_range.mpr (by omega))
  refine ⟨∑ i ∈ Finset.range (J + 1), K₀ i, (K01 0).trans (below 0 (Nat.zero_le _)), fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀ => ?_⟩
  have h := fun j (hj : j ≤ J) => h j K ((below j hj).trans hK) Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀
  have last : ∀ z ∈ Near C k₀ ρ δ, z ∈ Lasts (total fun x => times (C x) (N x)) (T 0) k b := fun z hz => by
    rw [T0]
    exact lasts_zero _ (sub hz.1) ((near_norm hz).trans hb)
  have first : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ (J + 1) * ε₁ * ∫ q in B, ‖Ψ q‖ ^ 2 := by
    intro S hS
    refine (cover_sum (fun x => by unfold heft; positivity) (fun j x => (start K R a₀ b₀ x ∈ Near C k₀ ρ δ → start K R a₀ b₀ x ∈ Lasts (total fun x => times (C x) (N x)) (T j) k b) ∧ ¬(start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b ∧ Schrodinger (fun s => ∑ y, N y (q j (start K R a₀ b₀ x) s) • (C y).energy (q j (start K R a₀ b₀ x) s)) (T j) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R a₀ b₀ x)))) (fun x hx => ?_) fun j hj S' hS' => (h j hj).1 S' fun x hx => ⟨(hS x (hS' x hx).1).1, (hS' x hx).2⟩).trans_eq (by ring)
    by_cases hz : start K R a₀ b₀ x ∈ Near C k₀ ρ δ
    · obtain ⟨j, hj, l, top⟩ := largest (fun j => start K R a₀ b₀ x ∈ Lasts (total fun x => times (C x) (N x)) (T j) k b) J (last _ hz)
      exact ⟨j, hj, fun _ => l, fun a => (hS x hx).2 ⟨hz, j, hj, l, a.2, top⟩⟩
    · exact ⟨0, Nat.zero_le _, fun a => (hz a).elim, fun a => hz a.1.1⟩
  have I0 : 0 ≤ ∫ q in B, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  refine ⟨fun S hS => (first S hS).trans (mul_le_mul_of_nonneg_right (by linarith) I0), fun Q cQ inside => ?_⟩
  obtain ⟨G, V, hG, hV, sum⟩ := (h 0 (Nat.zero_le _)).2 Q cQ inside
  have none : V = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => (hV x hx).2 (last _ (hV x hx).1)
  rw [none, Finset.sum_empty, add_zero] at sum
  refine ⟨G.filter fun x => Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x), fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  have rest := first (G.filter fun x => ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) fun x hx => ⟨(hG x (Finset.mem_filter.mp hx).1).1.1.1, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not G fun x => Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)] at sum
  have : ε * ∫ q in B, ‖Ψ q‖ ^ 2 = (J + 1) * ε₁ * (∫ q in B, ‖Ψ q‖ ^ 2) + ε₁ * ∫ q in B, ‖Ψ q‖ ^ 2 := by rw [← add_mul, e1]
  linarith

#print axioms lasts_zero
#print axioms near_norm
#print axioms largest
#print axioms cover_sum
#print axioms most_steps
end Wholeway
