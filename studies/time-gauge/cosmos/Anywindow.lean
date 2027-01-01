import Smallwindow

/- **The windows of the starts can be chosen before the lapse.**

What a state says at a start is asked within a distance `R` of its place. `Wholeway.most_steps` and `Smallwindow.follow` say that there is such an `R` for each lapse. They do not say that one `R` serves two lapses.

**What is proved.** Both theorems hold for every `R > 0` that is small enough. What small enough means does not depend on the lapse: all places within `R` of the region in which the histories are followed are in the open set in which the equation is known (`steps_any`, `follow_any`). The proofs are those of the two theorems; `R` is only given earlier. So the grid of starts and the weight of each start are the same for several lapses.

**What this does not show.** All limits of `Wholeway` and `Smallwindow` stay. The other numbers, such as `c₀`, `ρ` and `K₀`, still depend on the lapse. -/
namespace Anywindow
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Familypackets Mostof Mostgood Mostgravity Moststates Anygoes Everyfield Wholeway Fieldhistories
open Fieldway hiding follow
open Allthrough hiding all_way every_state

section Any
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {X : Type*} [Fintype X]

/-- **Nearly all of a state is followed to the end, for every window that is small enough.** As `Wholeway.most_steps`, but the radius `R` of the windows is given before the lapse `N` is used. Every `R` is allowed for which the places within `R` of `k` are in `U`. So the same `R` can serve several lapses. -/
theorem steps_any [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) (hR : Metric.cthickening R k ⊆ U) :
    ∃ c₀, 0 < c₀ ∧ ∀ P δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ (J : ℕ) (T : ℕ → ℝ) (b : ℝ), T 0 = 0 → (∀ j, 0 ≤ T j) → ρ ≤ b →
      ∃ (q p : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ → ℝ),
        (∀ j, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b, Motion (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) ∧ Goes (total fun x => times (C x) (N x)) (T j) (q j z) (p j z) (M j z) (c j z) (A j z) ∧ tube (T j) R (q j z) ⊆ Metric.cthickening R k) ∧
          Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) (T j) k b) M₀ (q j) (p j) (M j) (c j) (A j)) ∧
        ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K (Metric.cthickening R k) Ψ) →
          ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
            (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2) ∧
            ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
              ∃ G : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, Followed C N k₀ k ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) (start K R a₀ b₀ x)) ∧ c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  have within : k ⊆ U := (Metric.self_subset_cthickening k).trans hR
  obtain ⟨c₀, E, K₀, c0, E0, K01, good⟩ := places_good Uo many o self sN hk₀ hk sub R0 hR even₀ wide
  refine ⟨c₀, c0, fun P δ ε δ0 ε0 => ?_⟩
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

end Any

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Nearly all of each state tells time until its history leaves the region, for every window that is small enough.** As `Smallwindow.follow`. The radius `R` is given before the lapse. -/
theorem follow_any [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r' r₂ L Kₑ : ℝ} (a₂ : α₁ ≤ α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ ≤ β₁) (rr : r + 1 ≤ r') (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {R : ℝ} (R0 : 0 < R) (hR : Metric.cthickening R (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ)) ⊆ room α β r₂)
    (State : ℝ → ((Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → Prop)
    (solves : ∀ K Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → Solves univ K metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E Ψ Ψ₁ Ψ₂)
    (near : ∀ K, Kₑ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) :
    ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ (J : ℕ) (T : ℕ → ℝ) (b : ℝ), T 0 = 0 → (∀ j, 0 ≤ T j) → ρ ≤ b → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  have sub : (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₁ β₁ r' := fun q hq => ⟨⟨a₂.trans hq.1.1, hq.1.2.trans b₂⟩, fun x => (hq.2 x).trans rr⟩
  have near' : Metric.cthickening R (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ Metric.cthickening R (box α₁ β₁ r') := Metric.cthickening_subset_of_subset R sub
  have cB : IsCompact (Metric.cthickening R (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ))) := (box_compact α₁ β₁ r').cthickening
  obtain ⟨c₀, c0, h⟩ := steps_any (C := fun _ : Unit => law V E) (N := fun _ => N) (room_open α β r₂) (by simpa using many) (fun _ => weak_smooth (room_open α β r₂) (law_fine sV sE _)) (fun _ q _ u v => self q u v) (fun _ => sN.contDiffOn) (box_compact α₂ β₂ (r + 1)) (box_compact α₁ β₁ r') sub even₀ wide R0 hR
  refine ⟨c₀, c0, fun δ ε δ0 ε0 => ?_⟩
  obtain ⟨ρ, ρ0, h⟩ := h (√L) δ (ε * c₀ / ((1 + ε) * (L + 1))) δ0 (by positivity)
  refine ⟨ρ, ρ0, fun J T b T0 Tn hb => ?_⟩
  obtain ⟨q, p, M, c, A, fam, h⟩ := h J T b T0 Tn hb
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
  obtain ⟨hP, hΛ⟩ := both_conditions a₃ b₃ L0 (hR.trans (room_box α β r₂)) near' cΨ cΨ₁ (near K hKₑ Ψ Ψ₁ Ψ₂ st)
  have ob : Obeys (law V E) K (Metric.cthickening R (box α₁ β₁ r')) Ψ := strong_weak isOpen_univ cB (subset_univ _) (law_fine (m := m) sV sE univ).fit so
  obtain ⟨h₁, h₂⟩ := h K hK₀ Ψ Ψ₁ cΨ.continuousOn (fun i => (cΨ₁ i).continuousOn) (fun i q _ => so.slope i q (mem_univ q)) (fun _ => ob) hP a₀ b₀
  have is : ∀ z, Followed (fun _ : Unit => law V E) (fun _ => N) (box α₂ β₂ (r + 1)) (box α₁ β₁ r') ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) z → Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ z := fun z ⟨near, j, hj, lasts, follows, top⟩ => by
    obtain ⟨mo, go, tu⟩ := (fam j).1 z ⟨near, lasts⟩
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := (fam j).2 z ⟨near, lasts⟩
    simp only [Fintype.sum_unique] at follows
    exact ⟨near.2.1, j, hj, ⟨near.1, by rw [← law_ham V E]; exact near.2.2 (), mo, ⟨e₁, e₂⟩, tu.trans (hR.trans fun _ h => h.1), go, ⟨e₃, e₄, e₅⟩, follows⟩, lasts, top⟩
  obtain ⟨G, hG, sum⟩ := h₂ (box α₃ β₃ r) (box_compact _ _ _) (spots_inside g0 g1 g2 g3 K0 hKg)
  have q0 : 0 ≤ ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact ⟨G, fun x hx => is _ (hG x hx), (shares (f := 0) c0 ε0 L0 q0 hΛ (by simpa using h₁ ∅ (by simp)) sum).1,
    fun F hF => (shares c0 ε0 L0 q0 hΛ (h₁ F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b)⟩) sum).2⟩

#print axioms steps_any
#print axioms follow_any
end Anywindow
