import Moststates
import Wholeweight

/- **Nearly all of a state without time follows Schrödinger's equation.**

`Moststates` bounds the starts of a given set `Z` from which the content does not follow Schrödinger's equation. `Wholeweight` bounds what the state says at starts with large momenta and at starts that break the rule of an equation. Here both are put together, so that the result is about all starts of a grid with places in a bounded set.

A start is a place and a momentum of the heavy variables. The weight of a start is the square of what the state says there through a packet (`heft`). The starts in `Near` have a place in `k₀`, a momentum of at most `ρ`, and values of at most `δ` of Hamilton's functions.

**What is proved.** There is one equation without time for each of finitely many places, and any smooth lapse.
1. `others`: what the starts with larger momenta or larger values of Hamilton's functions say together.
2. `places_good`: let `Z` be a closed part of `Near` from which the histories last for the time `T`. A start is good if it is in `Z` and the content follows Schrödinger's equation from there with the relative error `r / √K`. All starts that are not good, except those in `Near` but not in `Z`, have together at most the share `E (P² + 1 / K) / ρ² + E (1 + ρ²)² / (δ² K) + D / r²` of the state near `k`. The good starts and the excepted ones have together at least `c₀` times the state on `Q`, less this share.
3. `starts_soon`: from any closed and bounded set of starts all histories last for some common time `T > 0`.
4. `most_follow`: with this the hypothesis on the histories is gone. Choose the allowed error, the allowed share, and a bound `P` for the momenta of the state. There is a time `T > 0`, and for all large `K` every state with such momenta that obeys the equations follows Schrödinger's equation from all starts up to this share. No history is given, and no form of the state is assumed.
5. `most_always`: the same for any time `T`, as large as one likes. Then there is a third kind of starts: those whose history leaves a given bounded region before the time `T`. All other starts are good up to the chosen share.
6. `most_every`: every state that obeys the equations, without any other condition. Instead of a bound for the momenta of the state, one chooses how large the momenta of the starts may be that are looked at. Of these starts, those that are neither good nor leave have together at most the chosen share.

**What this does not show.** In `places_good`, `most_follow` and `most_always` a bound `P` for the momenta of the state is a hypothesis. It does not follow from the equations, because the metric on the heavy variables can have both signs. The share is one of the integral of `‖Ψ‖²` over a bounded set `B` around `k₀`, which depends on the variables and is not a probability. If the state is much smaller on `Q` than on `B`, the second part says nothing. The time `T` in `most_follow` can be short: it gets shorter if larger momenta are let in. It does not depend on `K` or on the state. In `most_every` nothing is said about how much of the state has larger momenta. In `most_always` and `most_every` nothing is said about how much of the state leaves, and the number from which `K` has to be counted depends on `T`. The number from which `K` has to be counted is not computed. Starts near each other overlap, and one history is counted once for each place of the grid that it passes. It is not shown that there are states other than zero that obey the equations of many places that act on each other. -/
namespace Mostgood
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Manystarts Manytones Mostof Strongweak Anylapse Anygoes Wholestory Familypackets Moststates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {X : Type*} [Fintype X]

/-- **The starts that are counted.** The place is in `k₀`, the momentum is at most `ρ`, and Hamilton's function of each equation is at most `δ`. -/
def Near (C : X → Law ι W) (k₀ : Set (ι → ℝ)) (ρ δ : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) := {z | z.1 ∈ k₀ ∧ ∑ i, z.2 i ^ 2 ≤ ρ ^ 2 ∧ ∀ x, |ham (C x) z.2 z.1| ≤ δ}

/-- **The weight of a start** `z`, a place and a momentum: the square of what the state says there through the packet of the shape `M₀`. -/
noncomputable def heft (K R : ℝ) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (z : (ι → ℝ) × (ι → ℝ)) : ℝ := ‖begun K R M₀ Ψ z.1 z.2 []‖ ^ 2

omit [DecidableEq ι] in
/-- The weight of a start depends only on the state within the distance `R` of the place. -/
theorem heft_same {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) {k : Set (ι → ℝ)} {Ψ Ψ' : (ι → ℝ) → W} (e : ∀ q ∈ Metric.cthickening R k, Ψ' q = Ψ q) {z : (ι → ℝ) × (ι → ℝ)} (hz : z.1 ∈ k) : heft K R M₀ Ψ' z = heft K R M₀ Ψ z := by
  have t : tube 0 R (fun _ => z.1) ⊆ Metric.cthickening R k := tube_near R0 fun _ _ => hz
  rw [heft, heft, begun, begun, (seen_same R0 K (fun u hu => e u (t hu)) ⟨le_rfl, le_rfl⟩).2.1]

omit [DecidableEq ι] in
/-- The weight of a start is the square of the answer at the first moment. -/
theorem heft_is {Z : Set ((ι → ℝ) × (ι → ℝ))} {M₀ : ι → ι → ℂ} {q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ} {M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ} {c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ} {A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ} (be : Begins Z M₀ q p M c A) (K R : ℝ) (Ψ : (ι → ℝ) → W) {z : (ι → ℝ) × (ι → ℝ)} (hz : z ∈ Z) :
    ‖answer K R q p M c A Ψ z 0‖ ^ 2 = heft K R M₀ Ψ z := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be z hz
  rw [answer, ← beside_nil, begun_is e₁ e₂ e₃ e₄ e₅, heft]

omit [DecidableEq ι] [Fintype X] in
/-- Each component of a momentum of size at most `ρ` is at most `ρ`. -/
theorem push_le {ρ : ℝ} (ρ0 : 0 ≤ ρ) {p : ι → ℝ} (h : ∑ i, p i ^ 2 ≤ ρ ^ 2) : ‖p‖ ≤ ρ :=
  (pi_norm_le_iff_of_nonneg ρ0).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => p i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h) ρ0

omit [DecidableEq ι] [Fintype X] in
/-- The starts that are counted are a closed and bounded set. -/
theorem near_compact {C C' : X → Law ι W} {n : ℕ} (o : ∀ x, (C' x).Smooth n) {k₀ : Set (ι → ℝ)} (hk : IsCompact k₀) (same : ∀ q ∈ k₀, ∀ x p, ham (C' x) p q = ham (C x) p q) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (δ : ℝ) : IsCompact (Near C k₀ ρ δ) := by
  have e : Near C k₀ ρ δ = (k₀ ×ˢ Metric.closedBall (0 : ι → ℝ) ρ) ∩ ({z | ∑ i, z.2 i ^ 2 ≤ ρ ^ 2} ∩ ⋂ x, {z | |ham (C' x) z.2 z.1| ≤ δ}) := by
    ext z
    simp only [Near, mem_setOf_eq, mem_inter_iff, mem_prod, mem_iInter, mem_closedBall_zero_iff]
    constructor
    · exact fun h => ⟨⟨h.1, push_le ρ0 h.2.1⟩, h.2.1, fun x => by rw [same _ h.1]; exact h.2.2 x⟩
    · exact fun h => ⟨h.1.1, h.2.1, fun x => by rw [← same _ h.1.1]; exact h.2.2 x⟩
  rw [e]
  refine (hk.prod (isCompact_closedBall _ _)).inter_right ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun x => isClosed_le ?_ continuous_const))
  exact ((ham_both (o x)).continuous.comp (continuous_snd.prodMk continuous_fst)).abs

/-- **What the other starts say.** The laws, the state and the numbers are as in `Wholeweight.most_weight`. Take any finitely many starts of the grid with places in `k` at which the momentum is larger than `ρ` or one of Hamilton's functions is larger than `δ`. What the state says there, squared and added up, is at most `C (P² + 1 / K) / ρ² + C (1 + ρ²)² / (δ² K)` times the state near `k`. -/
theorem others [CompleteSpace W] {L : X → Law ι W} {n : ℕ} (o : ∀ x, (L x).Smooth n) {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {k : Set (ι → ℝ)} (kc : IsCompact k) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (U : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), IsOpen U → Metric.cthickening R k ⊆ U → Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (L x) K (Metric.cthickening R k) Ψ) →
      ∀ P : ℝ, ∑ i, ∫ q in Metric.cthickening R k, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 →
        ∀ (a₀ k₀ : ι → ℝ) (ρ δ : ℝ), 0 < ρ → 0 < δ → ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ z ∈ S, spot K a₀ z.1 ∈ k ∧ ¬(∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ ∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ)) →
          ∑ z ∈ S, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ (C * (P ^ 2 + 1 / K) / ρ ^ 2 + C * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K)) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  obtain ⟨C₁, C₁0, fast⟩ := Wholeweight.fast_share (W := W) pos even R0
  choose D D0 off using fun x => Wholeweight.off_share (W := W) (o x) pos even kc R0
  have S0 : 0 ≤ ∑ x, D x := Finset.sum_nonneg fun x _ => D0 x
  refine ⟨C₁ + ∑ x, D x, by positivity, fun K K1 U Ψ Ψ₁ Uo BU cΨ cΨ₁ slope so P hP a₀ k₀ ρ δ ρ0 δ0 S hS => ?_⟩
  have K0 : 0 < K := by linarith
  have Bc : IsCompact (Metric.cthickening R k) := kc.cthickening
  have iB : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (Metric.cthickening R k) := (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact Bc
  have iB₁ : ∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) (Metric.cthickening R k) := fun i => (((cΨ₁ i).mono BU).norm.pow 2).integrableOn_compact Bc
  have I0 : 0 ≤ ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := ⟨_, rfl⟩
  have h₁ := fast K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ (S.filter fun z => ρ ^ 2 < ∑ i, push K R k₀ z.2 i ^ 2) _ Bc.measurableSet BU iB iB₁ (fun z hz => Wholeweight.ball_near R0 (hS z (Finset.mem_filter.mp hz).1).1) P ρ ρ0 hP fun z hz => (Finset.mem_filter.mp hz).2
  have h₂ := fun x => off x K K1 Ψ cΨ (so x) a₀ k₀ (S.filter fun z => ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ δ < |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)|) (fun z hz => (hS z (Finset.mem_filter.mp hz).1).1) ρ δ δ0 fun z hz => (Finset.mem_filter.mp hz).2
  rw [← hI] at h₁ h₂ I0 ⊢
  obtain ⟨u, hu⟩ : ∃ u : (ι → ℤ) × (ι → ℤ) → ℝ, u = fun z => ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := ⟨_, rfl⟩
  have u0 : ∀ z, 0 ≤ u z := fun z => by rw [hu]; positivity
  have cover : S ⊆ (S.filter fun z => ρ ^ 2 < ∑ i, push K R k₀ z.2 i ^ 2) ∪ Finset.univ.biUnion fun x => S.filter fun z => ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ δ < |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| := fun z hz => by
    rw [Finset.mem_union, Finset.mem_biUnion]
    rcases lt_or_ge (ρ ^ 2) (∑ i, push K R k₀ z.2 i ^ 2) with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩)
    · have := (hS z hz).2
      push_neg at this
      obtain ⟨x, hx⟩ := this h
      exact Or.inr ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨hz, h, hx⟩⟩
  have two : ∀ S S' : Finset ((ι → ℤ) × (ι → ℤ)), ∑ z ∈ S ∪ S', u z ≤ ∑ z ∈ S, u z + ∑ z ∈ S', u z := fun S S' => by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => u0 z)
  have a : ∑ z ∈ S, u z ≤ C₁ * (P ^ 2 + 1 / K) / ρ ^ 2 * I + ∑ x, D x * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * I := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg cover fun z _ _ => u0 z).trans ((two _ _).trans (add_le_add ?_ ((Wholeweight.few_sum u0 _ _).trans (Finset.sum_le_sum fun x _ => ?_))))
    · rw [hu]; exact h₁
    · rw [hu]; exact h₂ x
  rw [hu] at a
  refine a.trans ?_
  rw [← Finset.sum_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) I0
  · gcongr
    linarith
  · rw [← Finset.sum_div, ← Finset.sum_mul]
    gcongr
    linarith

/-- A larger number in front makes the error larger. -/
theorem error_mono {E E' a b : ℝ} (h : E ≤ E') (a0 : 0 ≤ a) (b0 : 0 ≤ b) {ρ δ K : ℝ} (K0 : 0 < K) : E * a / ρ ^ 2 + E * b / (δ ^ 2 * K) ≤ E' * a / ρ ^ 2 + E' * b / (δ ^ 2 * K) := by gcongr

/-- **How much of a state follows Schrödinger's equation.** There is one equation without time for each place `x`, with coefficients that are smooth on an open set `U`, and any lapse `N x` that is smooth there. The starts in `Near` have a place in `k₀`, a momentum of at most `ρ`, and values of at most `δ` of Hamilton's functions. `Z` is a closed and bounded part of them. From each start in `Z` a history goes on for the time `T` and stays in `k`.

There are numbers `c₀ > 0`, `E`, `K₀`, which depend neither on `ρ`, `δ`, `T` and `Z` nor on the state, and a number `D`, which does not depend on the state. Let `K ≥ K₀`, and let `Ψ` be any state that obeys all the equations near `k`, whose slopes with the factor `1 / K` are at most `P²` times the state near `k₀`. Take any grid and any `r > 0`. A start is good if it is in `Z` and the content follows Schrödinger's equation from there with the relative error `r / √K` for the time `T`.

First, take any finitely many starts of the grid with places in `k₀` and momenta of any size that are neither good nor in `Near` but not in `Z`. They have together a weight of at most `E (P² + 1 / K) / ρ² + E (1 + ρ²)² / (δ² K) + D / r²` times the state near `k`. Second, for any closed and bounded set `Q` a little inside `k₀`, finitely many good starts, and finitely many that are in `Near` but not in `Z`, have together at least the weight `c₀` times the state on `Q`, less the same error. -/
theorem places_good [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ c₀ E K₀, 0 < c₀ ∧ 0 ≤ E ∧ 1 ≤ K₀ ∧ ∀ ρ δ T Z, 0 < ρ → 0 < δ → 0 ≤ T → IsCompact Z → Z ⊆ Near C k₀ ρ δ → (∀ z ∈ Z, ∃ q p, Motion (total fun x => times (C x) (N x)) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k) →
      ∃ q p M c A, (∀ z ∈ Z, Motion (total fun x => times (C x) (N x)) T (q z) (p z) ∧ Goes (total fun x => times (C x) (N x)) T (q z) (p z) (M z) (c z) (A z) ∧ ∀ s ∈ Icc 0 T, q z s ∈ k) ∧ Begins Z M₀ q p M c A ∧
        ∃ D, 0 ≤ D ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K (Metric.cthickening R k) Ψ) →
          ∀ P : ℝ, ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ (a₀ b₀ : ι → ℝ) (r : ℝ), 0 < r →
            (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ (start K R a₀ b₀ x ∈ Near C k₀ ρ δ → start K R a₀ b₀ x ∈ Z) ∧ ¬(start K R a₀ b₀ x ∈ Z ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ b₀ x)))) →
                ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ (E * (P ^ 2 + 1 / K) / ρ ^ 2 + E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) + D / r ^ 2) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2) ∧
            ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
              ∃ G V : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, start K R a₀ b₀ x ∈ Z ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ b₀ x))) ∧ (∀ x ∈ V, start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∧ start K R a₀ b₀ x ∉ Z) ∧
                c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ∑ x ∈ V, heft K R M₀ Ψ (start K R a₀ b₀ x) + (E * (P ^ 2 + 1 / K) / ρ ^ 2 + E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) + D / r ^ 2) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  have cB : IsCompact (Metric.cthickening R k) := hk.cthickening
  obtain ⟨B, Bc, inB, BU⟩ := exists_compact_between cB Uo room
  have inB' : Metric.cthickening R k ⊆ B := inB.trans interior_subset
  have k₀B : Metric.cthickening R k₀ ⊆ Metric.cthickening R k := Metric.cthickening_subset_of_subset R sub
  have k₀' : k₀ ⊆ B := (Metric.self_subset_cthickening k₀).trans (k₀B.trans inB')
  obtain ⟨C', N', o', -, -, -, at', state⟩ := stand_ins_in Uo o self sN Bc BU
  obtain ⟨c₀, E₁, K₀, c0, E₁0, K1, weight⟩ := Wholeweight.most_weight (W := W) o' wide even₀ hk₀ R0
  obtain ⟨E₂, E₂0, rest⟩ := others (W := W) o' wide even₀ hk₀ R0
  refine ⟨c₀, E₁ + E₂, K₀, c0, by positivity, K1, fun ρ δ T Z ρ0 δ0 T0 cZ ZN histories => ?_⟩
  obtain ⟨q, p, M, c, A, good, be, D, D0, few⟩ := places_few Uo many o self sN T0 cZ hk histories R0 room even₀ wide
  refine ⟨q, p, M, c, A, good, be, D, D0, fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ r r0 => ?_⟩
  have K1' : 1 ≤ K := K1.trans hK
  have K0 : 0 < K := by linarith
  obtain ⟨Ψ', cΨ', same, ob'⟩ := state Ψ cΨ
  have I : ∀ S ⊆ B, MeasurableSet S → ∫ q in S, ‖Ψ' q‖ ^ 2 = ∫ q in S, ‖Ψ q‖ ^ 2 := fun S hS mS => setIntegral_congr_fun mS fun u hu => by simp only [same u (hS hu)]
  have mk₀ : MeasurableSet (Metric.cthickening R k₀) := hk₀.cthickening.measurableSet
  have slope' : ∀ i, SlopeOn (interior B) (along i) Ψ' (Ψ₁ i) := fun i u hu => by
    refine (slope i u (BU (interior_subset hu))).congr_of_eventuallyEq ?_
    have ct : ContinuousAt (fun t : ℝ => u + t • along i) 0 := by fun_prop
    refine Filter.eventually_of_mem (ct (isOpen_interior.mem_nhds (by simpa using hu))) fun t ht => same _ (interior_subset ht)
  have hP' : ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ' q‖ ^ 2 := by rw [I _ (k₀B.trans inB') mk₀]; exact hP
  have ob'' : ∀ x, Obeys (C' x) K (Metric.cthickening R k₀) Ψ' := fun x => obeys_less k₀B (ob' _ inB' K x (ob x))
  have cΨ₁' : ∀ i, ContinuousOn (Ψ₁ i) (interior B) := fun i => (cΨ₁ i).mono (interior_subset.trans BU)
  have heft' : ∀ x : (ι → ℤ) × (ι → ℤ), spot K a₀ x.1 ∈ k₀ → ‖begun K R M₀ Ψ' (spot K a₀ x.1) (push K R b₀ x.2) []‖ ^ 2 = heft K R M₀ Ψ (start K R a₀ b₀ x) := fun x hx => heft_same R0 K M₀ (fun u hu => same u (inB' (k₀B hu))) (z := start K R a₀ b₀ x) hx
  have iΨ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (Metric.cthickening R k) := ((cΨ.mono room).norm.pow 2).integrableOn_compact cB
  have grow : ∫ q in Metric.cthickening R k₀, ‖Ψ' q‖ ^ 2 ≤ ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    rw [I _ (k₀B.trans inB') mk₀]
    exact setIntegral_mono_set iΨ (Filter.Eventually.of_forall fun q => by positivity) k₀B.eventuallyLE
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun _ => by positivity
  obtain ⟨Follows, hF⟩ : ∃ S : (ι → ℤ) × (ι → ℤ) → Prop, S = fun x => Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ b₀ x)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (ι → ℤ) × (ι → ℤ) → ℝ, u = fun x => heft K R M₀ Ψ (start K R a₀ b₀ x) := ⟨_, rfl⟩
  have near : ∀ x : (ι → ℤ) × (ι → ℤ), spot K a₀ x.1 ∈ k₀ → (start K R a₀ b₀ x ∈ Near C k₀ ρ δ ↔ ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2 ∧ ∀ y, |ham (C' y) (push K R b₀ x.2) (spot K a₀ x.1)| ≤ δ) := fun x hx =>
    ⟨fun h => ⟨h.2.1, fun y => by rw [(at' _ (k₀' hx) y).2.2]; exact h.2.2 y⟩, fun h => ⟨hx, h.1, fun y => by rw [start, ← (at' _ (k₀' hx) y).2.2]; exact h.2 y⟩⟩
  have bad : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, start K R a₀ b₀ x ∈ Z ∧ ¬Follows x) → ∑ x ∈ S, u x ≤ D / r ^ 2 * J := fun S hS => by
    have h := few K K1' Ψ cΨ ob r r0 a₀ b₀ S fun x hx => by have := hS x hx; rw [hF] at this; exact this
    rw [hJ]
    refine (Finset.sum_congr rfl fun x hx => ?_).trans_le h
    rw [hu, heft_is be K R Ψ (hS x hx).1]
  have far' : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ start K R a₀ b₀ x ∉ Near C k₀ ρ δ) → ∑ x ∈ S, u x ≤ (E₂ * (P ^ 2 + 1 / K) / ρ ^ 2 + E₂ * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K)) * J := fun S hS => by
    have h := rest K K1' (interior B) Ψ' Ψ₁ isOpen_interior (k₀B.trans inB) cΨ' cΨ₁' slope' ob'' P hP' a₀ b₀ ρ δ ρ0 δ0 S fun x hx => ⟨(hS x hx).1, fun h => (hS x hx).2 ((near x (hS x hx).1).mpr h)⟩
    rw [← hJ] at grow
    refine (Finset.sum_congr rfl fun x hx => ?_).trans_le (h.trans (mul_le_mul_of_nonneg_left grow (by positivity)))
    rw [hu, heft' x (hS x hx).1]
  have m₁ := mul_le_mul_of_nonneg_right (error_mono (E := E₁) (E' := E₁ + E₂) (a := P ^ 2 + 1 / K) (b := (1 + ρ ^ 2) ^ 2) (ρ := ρ) (δ := δ) (by linarith) (by positivity) (by positivity) K0) J0
  have m₂ := mul_le_mul_of_nonneg_right (error_mono (E := E₂) (E' := E₁ + E₂) (a := P ^ 2 + 1 / K) (b := (1 + ρ ^ 2) ^ 2) (ρ := ρ) (δ := δ) (by linarith) (by positivity) (by positivity) K0) J0
  rw [← hJ, add_mul _ (D / r ^ 2)]
  refine ⟨fun S hS => ?_, fun Q cQ inside => ?_⟩
  · have h₁ := far' (S.filter fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ) fun x hx => ⟨(hS x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
    have h₂ := bad (S.filter fun x => ¬start K R a₀ b₀ x ∉ Near C k₀ ρ δ) fun x hx => by
      obtain ⟨-, j, n⟩ := hS x (Finset.mem_filter.mp hx).1
      have i := j (not_not.mp (Finset.mem_filter.mp hx).2)
      exact ⟨i, fun f => n ⟨i, by rw [hF] at f; exact f⟩⟩
    have h := Finset.sum_filter_add_sum_filter_not S (fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ) u
    simp only [hu] at h h₁ h₂
    linarith
  · have finite := Manytones.places_few hk₀.isBounded K0 a₀
    obtain ⟨G, hG, sum⟩ := weight K hK (interior B) Ψ' Ψ₁ isOpen_interior (k₀B.trans inB) cΨ' cΨ₁' slope' ob'' P hP' a₀ b₀ Q cQ finite.toFinset (fun m hm => finite.mem_toFinset.mp hm) (fun m ⟨u, hu, h⟩ => finite.mem_toFinset.mpr (inside u hu _ h)) ρ δ ρ0 δ0
    have QB : Q ⊆ B := fun u hu => k₀' (inside u hu u (by simp only [sub_self, far, Pi.zero_apply]; simp; positivity))
    have inZ : ∀ x ∈ G, spot K a₀ x.1 ∈ k₀ ∧ start K R a₀ b₀ x ∈ Near C k₀ ρ δ := fun x hx => by
      obtain ⟨h₁, h₂⟩ := (hG x).mp hx
      have h₁' := finite.mem_toFinset.mp h₁
      exact ⟨h₁', (near x h₁').mpr h₂⟩
    have sum' : ∑ z ∈ G, ‖begun K R M₀ Ψ' (spot K a₀ z.1) (push K R b₀ z.2) []‖ ^ 2 = ∑ x ∈ G, u x := Finset.sum_congr rfl fun x hx => by rw [hu, heft' x (inZ x hx).1]
    obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = G.filter fun x => start K R a₀ b₀ x ∈ Z := ⟨_, rfl⟩
    have in₁ : ∀ x ∈ G₁, start K R a₀ b₀ x ∈ Z := fun x hx => by rw [hG₁] at hx; exact (Finset.mem_filter.mp hx).2
    have b := bad (G₁.filter fun x => ¬Follows x) fun x hx => ⟨in₁ x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    rw [← hJ] at grow
    have m := mul_le_mul_of_nonneg_left grow (by positivity : 0 ≤ E₁ * (P ^ 2 + 1 / K) / ρ ^ 2 + E₁ * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K))
    rw [I Q QB cQ.measurableSet, sum', ← Finset.sum_filter_add_sum_filter_not G (fun x => start K R a₀ b₀ x ∈ Z), ← hG₁, ← Finset.sum_filter_add_sum_filter_not G₁ Follows] at sum
    refine ⟨G₁.filter Follows, G.filter fun x => start K R a₀ b₀ x ∉ Z, fun x hx => ⟨in₁ x (Finset.mem_filter.mp hx).1, ?_⟩, fun x hx => ⟨(inZ x (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩, ?_⟩
    · have := (Finset.mem_filter.mp hx).2
      rw [hF] at this
      exact this
    · have s' : ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) = ∑ x ∈ S, u x := fun S => by rw [hu]
      rw [s', s']
      linarith

/-- **Histories last for a while, all together.** Take any closed and bounded set `Z` of starts whose places are in a closed and bounded set `k₀`, and any room `η` around `k₀` in `U`. There is a time `T > 0` such that from each of these starts a history goes on for the time `T` and stays within the distance `η` of `k₀`. -/
theorem starts_soon [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ : Set (ι → ℝ)} (hk₀ : IsCompact k₀) {η : ℝ} (η0 : 0 < η) (room : Metric.cthickening η k₀ ⊆ U) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z) (places : ∀ z ∈ Z, z.1 ∈ k₀) :
    ∃ T, 0 < T ∧ ∀ z ∈ Z, ∃ q p, Motion (total fun x => times (C x) (N x)) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ Metric.cthickening η k₀ := by
  have ck : IsCompact (Metric.cthickening η k₀) := hk₀.cthickening
  obtain ⟨C', N', o', -, sN', alike, -, -⟩ := stand_ins_in Uo o self sN ck room
  have so := total_smooth fun x => times_smooth (o' x) (sN' x)
  obtain ⟨L, hL⟩ : ∃ L, L = total fun x => times (C' x) (N' x) := ⟨_, rfl⟩
  rw [← hL] at so
  obtain ⟨r', hr'⟩ := hZ.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨r, r0, hr⟩ : ∃ r, 0 ≤ r ∧ ∀ z ∈ Z, ‖z‖ ≤ r := ⟨max r' 0, le_max_right _ _, fun z hz => (hr' z hz).trans (le_max_left _ _)⟩
  have r1 : 0 ≤ r + 1 := by linarith
  obtain ⟨l, l0, lip⟩ := field_lip so (r + 1)
  obtain ⟨b', hb'⟩ := (isCompact_closedBall (0 : (ι → ℝ) × (ι → ℝ)) (r + 1)).exists_bound_of_continuousOn (field_smooth so).continuous.continuousOn
  obtain ⟨b, b0, hb⟩ : ∃ b, 0 < b ∧ ∀ z, ‖field L (clips (r + 1) z)‖ ≤ b := ⟨max b' 1, lt_max_of_lt_right one_pos, fun z => (hb' _ (mem_closedBall_zero_iff.mpr (clips_le r1 z))).trans (le_max_left _ _)⟩
  have m0 : 0 < min 1 η := lt_min one_pos η0
  obtain ⟨T, hT⟩ : ∃ T, T = min 1 η / b := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have bT : b * T = min 1 η := by rw [hT]; field_simp
  obtain ⟨Y, -, hY⟩ := flow (f := fun x => field L (clips (r + 1) x)) l0 (fun x w => (lip _ (mem_closedBall_zero_iff.mpr (clips_le r1 x)) _ (mem_closedBall_zero_iff.mpr (clips_le r1 w))).trans (mul_le_mul_of_nonneg_left (clips_near _ x w) l0.le)) T0.le hZ
  refine ⟨T, T0, fun z hz => ?_⟩
  obtain ⟨start, goes⟩ := hY ⟨z, hz⟩
  have near : ∀ s ∈ Icc 0 T, ‖Y (⟨z, hz⟩, s) - z‖ ≤ min 1 η := fun s hs => by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => Y (⟨z, hz⟩, s)) (C := b) (fun s hs => (goes s hs).hasDerivWithinAt) (fun s _ => hb _) s hs
    beta_reduce at h
    rw [start, sub_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hs.2 b0.le).trans_eq bT)
  have stays : ∀ s ∈ Icc 0 T, (Y (⟨z, hz⟩, s)).1 ∈ Metric.cthickening η k₀ := fun s hs =>
    Metric.mem_cthickening_of_dist_le _ z.1 η _ (places z hz) (by rw [dist_eq_norm]; exact (norm_fst_le (Y (⟨z, hz⟩, s) - z)).trans ((near s hs).trans (min_le_right _ _)))
  have moves : Motion L T (fun s => (Y (⟨z, hz⟩, s)).1) fun s => (Y (⟨z, hz⟩, s)).2 := motion_iff.mpr fun s hs => by
    have h := goes s hs
    beta_reduce at h
    have small : ‖Y (⟨z, hz⟩, s)‖ ≤ r + 1 := by
      have h₁ := norm_le_norm_add_norm_sub' (Y (⟨z, hz⟩, s)) z
      have h₂ := (near s hs).trans (min_le_left _ _)
      have h₃ := hr z hz
      linarith
    rw [clips_is small] at h
    exact h
  rw [hL] at moves
  exact ⟨_, _, motion_same (fun s hs => (alike _ (stays s hs)).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩) moves, by simp only [start], by simp only [start], stays⟩

/-- The three parts of the error are each at most a third of `ε`, if `ρ` and then `K` are large. -/
theorem small_parts {E D P ε η δ : ℝ} (E0 : 0 ≤ E) (ε0 : 0 < ε) (η0 : 0 < η) (δ0 : 0 < δ) {ρ : ℝ} (ρ0 : 0 < ρ) (hρ : 3 * E * (P ^ 2 + 1) / ε ≤ ρ ^ 2) {K : ℝ} (K1 : 1 ≤ K) (h₁ : 3 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * ε) ≤ K) (h₂ : 3 * D / (η ^ 2 * ε) ≤ K) :
    E * (P ^ 2 + 1 / K) / ρ ^ 2 + E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) + D / (η * √K) ^ 2 ≤ ε := by
  have K0 : 0 < K := by linarith
  have a : E * (P ^ 2 + 1 / K) / ρ ^ 2 ≤ ε / 3 := by
    have s : 1 / K ≤ 1 := by rw [div_le_one K0]; exact K1
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ε0] at hρ
    have := mul_le_mul_of_nonneg_left s E0
    nlinarith
  have b : E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) ≤ ε / 3 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h₁
    nlinarith
  have c : D / (η * √K) ^ 2 ≤ ε / 3 := by
    rw [mul_pow, Real.sq_sqrt K0.le, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h₂
    nlinarith
  linarith

/-- **Nearly all of a state follows Schrödinger's equation, and no history is given.** There is one equation without time for each place `x`, with coefficients that are smooth on an open set `U`, and any lapse `N x` that is smooth there. Take any closed and bounded part `k₀` of `U`. There are a radius `R`, a closed and bounded set `B` in `U` and a number `c₀ > 0` with this property. Choose how large the momenta of the state may be (`P`), which share may fail (`ε`), and how far Hamilton's functions may be from zero (`δ`). Then there are a time `T > 0` and a packet for each start. Now choose which error is allowed (`η`), as small as one likes. For all `K` from some number on, and for every state that obeys all the equations and whose momenta near `k₀` are at most `P` in the mean, the following is true for the starts of any grid with places in `k₀`. A start is good if Hamilton's functions are at most `δ` there, a history goes on from it for the time `T`, and the content follows Schrödinger's equation along this history with the relative error `η`.

First, all starts that are not good have together at most the weight `ε` times the state on `B`. Second, for every closed and bounded set `Q` a little inside `k₀`, the good starts have together at least the weight `c₀` times the state on `Q`, less `ε` times the state on `B`. -/
theorem most_follow [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (within : k₀ ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ T, 0 < T ∧
      ∃ q p M c A, (∀ z ∈ Near C k₀ ρ δ, Motion (total fun x => times (C x) (N x)) T (q z) (p z) ∧ Goes (total fun x => times (C x) (N x)) T (q z) (p z) (M z) (c z) (A z) ∧ tube T R (q z) ⊆ B) ∧ Begins (Near C k₀ ρ δ) M₀ q p M c A ∧
        ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K B Ψ) →
          ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
            (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ¬(start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T η (answer K R q p M c A Ψ (start K R a₀ b₀ x)))) →
                ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2) ∧
            ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
              ∃ G : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T η (answer K R q p M c A Ψ (start K R a₀ b₀ x))) ∧
                c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨κ, κ0, hκ⟩ := hk₀.exists_cthickening_subset_open Uo within
  have ck : IsCompact (Metric.cthickening κ k₀) := hk₀.cthickening
  have sub : k₀ ⊆ Metric.cthickening κ k₀ := Metric.self_subset_cthickening k₀
  obtain ⟨R, R0, hR⟩ := ck.exists_cthickening_subset_open Uo hκ
  obtain ⟨c₀, E, K₀, c0, E0, K01, good⟩ := places_good Uo many o self sN hk₀ ck sub R0 hR even₀ wide
  refine ⟨R, Metric.cthickening R (Metric.cthickening κ k₀), c₀, R0, ck.cthickening, hR, Metric.cthickening_subset_of_subset R sub, c0, fun P δ ε δ0 ε0 => ?_⟩
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 3 * E * (P ^ 2 + 1) / ε ≤ ρ ^ 2 := ⟨√(3 * E * (P ^ 2 + 1) / ε + 1), by positivity, by rw [Real.sq_sqrt (by positivity)]; linarith⟩
  obtain ⟨C', N', o', -, -, -, at', -⟩ := stand_ins_in Uo o self sN ck hκ
  have cZ : IsCompact (Near C k₀ ρ δ) := near_compact o' hk₀ (fun q hq x p => (at' q (sub hq) x).2.2 p) ρ0.le δ
  obtain ⟨T, T0, histories⟩ := starts_soon Uo o self sN hk₀ κ0 hκ cZ fun z hz => hz.1
  obtain ⟨q, p, M, c, A, all, be, D, -, h⟩ := good ρ δ T _ ρ0 δ0 T0.le cZ subset_rfl histories
  refine ⟨ρ, T, T0, q, p, M, c, A, fun z hz => ⟨(all z hz).1, (all z hz).2.1, tube_near R0 (all z hz).2.2⟩, be, fun η η0 => ⟨max K₀ (max (3 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * ε)) (3 * D / (η ^ 2 * ε))), K01.trans (le_max_left _ _), fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀ => ?_⟩⟩
  have k1 := (le_max_left _ _).trans hK
  have k2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K1 : 1 ≤ K := K01.trans k1
  have rK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨h₁, h₂⟩ := h K k1 Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ (η * √K) (by positivity)
  have le := mul_le_mul_of_nonneg_right (small_parts (P := P) E0 ε0 η0 δ0 ρ0 hρ K1 k2 k3) (integral_nonneg (μ := volume.restrict (Metric.cthickening R (Metric.cthickening κ k₀))) (f := fun q => ‖Ψ q‖ ^ 2) fun _ => by positivity)
  rw [mul_div_cancel_right₀ _ rK.ne'] at h₁ h₂
  refine ⟨fun S hS => (h₁ S fun x hx => ⟨(hS x hx).1, id, (hS x hx).2⟩).trans le, fun Q cQ inside => ?_⟩
  obtain ⟨G, V, hG, hV, sum⟩ := h₂ Q cQ inside
  have none : V = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => (hV x hx).2 (hV x hx).1
  rw [none, Finset.sum_empty, add_zero] at sum
  exact ⟨G, hG, sum.trans (add_le_add le_rfl le)⟩

/-- **The starts whose history lasts.** Hamilton's equations have a solution with this start for the time `T` that stays in `k` and whose momentum stays at most `b`. -/
def Lasts (L : Law ι W) (T : ℝ) (k : Set (ι → ℝ)) (b : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) := {z | ∃ q p, Motion L T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k ∧ ‖p s‖ ≤ b}

/-- The starts of a closed and bounded set whose history lasts are again a closed and bounded set. -/
theorem lasts_compact {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {k : Set (ι → ℝ)} (hk : IsCompact k) (b : ℝ) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z) : IsCompact (Z ∩ Lasts L T k b) := by
  obtain ⟨r', hr'⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨r, hr⟩ : ∃ r, r = max (max r' b) 0 := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact le_max_right _ _
  have small : ∀ z : (ι → ℝ) × (ι → ℝ), z.1 ∈ k → ‖z.2‖ ≤ b → ‖z‖ ≤ r := fun z h₁ h₂ => by
    rw [hr]
    exact norm_prod_le_iff.mpr ⟨((hr' z.1 h₁).trans (le_max_left _ _)).trans (le_max_left _ _), (h₂.trans (le_max_right _ _)).trans (le_max_left _ _)⟩
  obtain ⟨l, l0, lip⟩ := field_lip o r
  have lip' : ∀ x w, ‖field L (clips r x) - field L (clips r w)‖ ≤ l * ‖x - w‖ := fun x w =>
    (lip _ (mem_closedBall_zero_iff.mpr (clips_le r0 x)) _ (mem_closedBall_zero_iff.mpr (clips_le r0 w))).trans (mul_le_mul_of_nonneg_left (clips_near _ x w) l0.le)
  obtain ⟨Y, cY, hY⟩ := flow (f := fun x => field L (clips r x)) l0 lip' T0 hZ
  haveI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have closed : IsClosed {z : Z | ∀ s ∈ Icc 0 T, (Y (z, s)).1 ∈ k ∧ ‖(Y (z, s)).2‖ ≤ b} := by
    have e : {z : Z | ∀ s ∈ Icc 0 T, (Y (z, s)).1 ∈ k ∧ ‖(Y (z, s)).2‖ ≤ b} = ⋂ s ∈ Icc 0 T, {z : Z | (Y (z, s)).1 ∈ k} ∩ {z : Z | ‖(Y (z, s)).2‖ ≤ b} := by
      ext z
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff]
    rw [e]
    exact isClosed_biInter fun s _ => (hk.isClosed.preimage (by fun_prop : Continuous fun z : Z => (Y (z, s)).1)).inter (isClosed_le (by fun_prop) continuous_const)
  have e : Z ∩ Lasts L T k b = Subtype.val '' {z : Z | ∀ s ∈ Icc 0 T, (Y (z, s)).1 ∈ k ∧ ‖(Y (z, s)).2‖ ≤ b} := by
    ext z
    constructor
    · rintro ⟨hz, q, p, y, a, c, stays⟩
      refine ⟨⟨z, hz⟩, fun s hs => ?_, rfl⟩
      have one := same (S := univ) (fun x _ w _ => lip' x w) (y := fun s => Y (⟨z, hz⟩, s)) (z := fun s => (q s, p s)) (fun s hs => ⟨mem_univ _, (hY ⟨z, hz⟩).2 s hs⟩)
        (fun s hs => ⟨mem_univ _, by rw [clips_is (small _ (stays s hs).1 (stays s hs).2)]; exact motion_iff.mp y s hs⟩) (by simp only [(hY ⟨z, hz⟩).1, a, c]) s hs
      beta_reduce at one
      rw [one]
      exact stays s hs
    · rintro ⟨⟨z, hz⟩, stays, rfl⟩
      refine ⟨hz, fun s => (Y (⟨z, hz⟩, s)).1, fun s => (Y (⟨z, hz⟩, s)).2, motion_iff.mpr fun s hs => ?_, by simp only [(hY ⟨z, hz⟩).1], by simp only [(hY ⟨z, hz⟩).1], stays⟩
      have h := (hY ⟨z, hz⟩).2 s hs
      beta_reduce at h
      rw [clips_is (small _ (stays s hs).1 (stays s hs).2)] at h
      exact h
  rw [e]
  exact closed.isCompact.image continuous_subtype_val

/-- **For any length of time.** As `most_follow`, but the time `T` can be chosen, as large as one likes. So can a closed and bounded set `k` around `k₀`, in which the histories are followed, and a bound `b` for their momenta. A start leaves if its history does not last for the time `T` in `k` with a momentum of at most `b`. First, all starts that are neither good nor leave have together at most the weight `ε` times the state on `B`. Second, the good starts and those that leave have together at least the weight `c₀` times the state on `Q`, less `ε` times the state on `B`. -/
theorem most_always [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ, ∀ T b, 0 ≤ T →
      ∃ q p M c A, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b, Motion (total fun x => times (C x) (N x)) T (q z) (p z) ∧ Goes (total fun x => times (C x) (N x)) T (q z) (p z) (M z) (c z) (A z) ∧ tube T R (q z) ⊆ B) ∧ Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b) M₀ q p M c A ∧
        ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), ContinuousOn Ψ U → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (C x) K B Ψ) →
          ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : ι → ℝ,
            (∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ (start K R a₀ b₀ x ∈ Near C k₀ ρ δ → start K R a₀ b₀ x ∈ Lasts (total fun x => times (C x) (N x)) T k b) ∧
                ¬(start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T η (answer K R q p M c A Ψ (start K R a₀ b₀ x)))) →
                ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2) ∧
            ∀ Q : Set (ι → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀) →
              ∃ G V : Finset ((ι → ℤ) × (ι → ℤ)), (∀ x ∈ G, start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T η (answer K R q p M c A Ψ (start K R a₀ b₀ x))) ∧
                (∀ x ∈ V, start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∧ start K R a₀ b₀ x ∉ Lasts (total fun x => times (C x) (N x)) T k b) ∧
                c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ∑ x ∈ V, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨R, R0, hR⟩ := hk.exists_cthickening_subset_open Uo within
  obtain ⟨c₀, E, K₀, c0, E0, K01, good⟩ := places_good Uo many o self sN hk₀ hk sub R0 hR even₀ wide
  refine ⟨R, Metric.cthickening R k, c₀, R0, hk.cthickening, hR, Metric.cthickening_subset_of_subset R sub, c0, fun P δ ε δ0 ε0 => ?_⟩
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 3 * E * (P ^ 2 + 1) / ε ≤ ρ ^ 2 := ⟨√(3 * E * (P ^ 2 + 1) / ε + 1), by positivity, by rw [Real.sq_sqrt (by positivity)]; linarith⟩
  refine ⟨ρ, fun T b T0 => ?_⟩
  obtain ⟨C', N', o', -, sN', alike, at', -⟩ := stand_ins_in Uo o self sN hk within
  have cN : IsCompact (Near C k₀ ρ δ) := near_compact o' hk₀ (fun q hq x p => (at' q (sub hq) x).2.2 p) ρ0.le δ
  have e : Lasts (total fun x => times (C x) (N x)) T k b = Lasts (total fun x => times (C' x) (N' x)) T k b := by
    ext z
    constructor
    · rintro ⟨q, p, y, a, c, stays⟩
      exact ⟨q, p, motion_same (fun s hs => alike _ (stays s hs).1) y, a, c, stays⟩
    · rintro ⟨q, p, y, a, c, stays⟩
      exact ⟨q, p, motion_same (fun s hs => (alike _ (stays s hs).1).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩) y, a, c, stays⟩
  have cZ : IsCompact (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b) := by
    rw [e]
    exact lasts_compact (total_smooth fun x => times_smooth (o' x) (sN' x)) T0 hk b cN
  obtain ⟨q, p, M, c, A, all, be, D, -, h⟩ := good ρ δ T _ ρ0 δ0 T0 cZ inter_subset_left fun z hz => by
    obtain ⟨q, p, y, a, c, stays⟩ := hz.2
    exact ⟨q, p, y, a, c, fun s hs => (stays s hs).1⟩
  refine ⟨q, p, M, c, A, fun z hz => ⟨(all z hz).1, (all z hz).2.1, tube_near R0 (all z hz).2.2⟩, be, fun η η0 => ⟨max K₀ (max (3 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * ε)) (3 * D / (η ^ 2 * ε))), K01.trans (le_max_left _ _), fun K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀ => ?_⟩⟩
  have k1 := (le_max_left _ _).trans hK
  have k2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K1 : 1 ≤ K := K01.trans k1
  have rK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨h₁, h₂⟩ := h K k1 Ψ Ψ₁ cΨ cΨ₁ slope ob P hP a₀ b₀ (η * √K) (by positivity)
  have le := mul_le_mul_of_nonneg_right (small_parts (P := P) E0 ε0 η0 δ0 ρ0 hρ K1 k2 k3) (integral_nonneg (μ := volume.restrict (Metric.cthickening R k)) (f := fun q => ‖Ψ q‖ ^ 2) fun _ => by positivity)
  rw [mul_div_cancel_right₀ _ rK.ne'] at h₁ h₂
  refine ⟨fun S hS => (h₁ S fun x hx => ⟨(hS x hx).1, fun i => ⟨i, (hS x hx).2.1 i⟩, (hS x hx).2.2⟩).trans le, fun Q cQ inside => ?_⟩
  obtain ⟨G, V, hG, hV, sum⟩ := h₂ Q cQ inside
  exact ⟨G, V, hG, fun x hx => ⟨(hV x hx).1, fun l => (hV x hx).2 ⟨(hV x hx).1, l⟩⟩, sum.trans (add_le_add le_rfl le)⟩

/-- **What the starts that break a rule say**, for momenta of at most `ρ`. The slopes of the state are not bounded here. -/
theorem broken [CompleteSpace W] {L : X → Law ι W} {n : ℕ} (o : ∀ x, (L x).Smooth n) {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {k : Set (ι → ℝ)} (kc : IsCompact k) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → (∀ x, Obeys (L x) K (Metric.cthickening R k) Ψ) →
      ∀ (a₀ k₀ : ι → ℝ) (ρ δ : ℝ), 0 < δ → ∀ S : Finset ((ι → ℤ) × (ι → ℤ)), (∀ z ∈ S, spot K a₀ z.1 ∈ k ∧ ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ ¬∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ) →
        ∑ z ∈ S, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  choose D D0 off using fun x => Wholeweight.off_share (W := W) (o x) pos even kc R0
  refine ⟨∑ x, D x, Finset.sum_nonneg fun x _ => D0 x, fun K K1 Ψ cΨ so a₀ k₀ ρ δ δ0 S hS => ?_⟩
  have h₂ := fun x => off x K K1 Ψ cΨ (so x) a₀ k₀ (S.filter fun z => δ < |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)|) (fun z hz => (hS z (Finset.mem_filter.mp hz).1).1) ρ δ δ0 fun z hz => ⟨(hS z (Finset.mem_filter.mp hz).1).2.1, (Finset.mem_filter.mp hz).2⟩
  have cover : S ⊆ Finset.univ.biUnion fun x => S.filter fun z => δ < |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| := fun z hz => by
    have := (hS z hz).2.2
    push_neg at this
    obtain ⟨x, hx⟩ := this
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨hz, hx⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg cover fun z _ _ => by positivity).trans ((Wholeweight.few_sum (fun z => by positivity) _ _).trans ((Finset.sum_le_sum fun x _ => h₂ x).trans_eq ?_))
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]

/-- Both parts of the error are each at most half of `ε`, if `K` is large. -/
theorem two_parts {E D ε η δ ρ : ℝ} (ε0 : 0 < ε) (η0 : 0 < η) (δ0 : 0 < δ) {K : ℝ} (K1 : 1 ≤ K) (h₁ : 2 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * ε) ≤ K) (h₂ : 2 * D / (η ^ 2 * ε) ≤ K) :
    E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) + D / (η * √K) ^ 2 ≤ ε := by
  have K0 : 0 < K := by linarith
  have b : E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h₁
    nlinarith
  have c : D / (η * √K) ^ 2 ≤ ε / 2 := by
    rw [mul_pow, Real.sq_sqrt K0.le, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h₂
    nlinarith
  linarith

/-- **Every state, without any condition.** As `most_always`, but nothing at all is asked of the state besides the equations. Choose how large the momenta of the starts may be that are looked at (`ρ`), the time `T`, the error `η`, the share `ε` and the amount `δ`. For all `K` from some number on, and for every continuous state that obeys all the equations near `k`: of the starts of any grid with places in `k₀` and momenta of at most `ρ`, those that are neither good nor leave have together at most the weight `ε` times the state on `B`. -/
theorem most_every [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k₀ k : Set (ι → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B, 0 < R ∧ IsCompact B ∧ B ⊆ U ∧ ∀ ρ δ ε T b : ℝ, 0 ≤ ρ → 0 < δ → 0 < ε → 0 ≤ T →
      ∃ q p M c A, (∀ z ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b, Motion (total fun x => times (C x) (N x)) T (q z) (p z) ∧ Goes (total fun x => times (C x) (N x)) T (q z) (p z) (M z) (c z) (A z) ∧ tube T R (q z) ⊆ B) ∧ Begins (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b) M₀ q p M c A ∧
        ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ x, Obeys (C x) K B Ψ) → ∀ (a₀ b₀ : ι → ℝ) (S : Finset ((ι → ℤ) × (ι → ℤ))),
          (∀ x ∈ S, spot K a₀ x.1 ∈ k₀ ∧ ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2 ∧ (start K R a₀ b₀ x ∈ Near C k₀ ρ δ → start K R a₀ b₀ x ∈ Lasts (total fun x => times (C x) (N x)) T k b) ∧
              ¬(start K R a₀ b₀ x ∈ Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b ∧ Schrodinger (fun s => ∑ y, N y (q (start K R a₀ b₀ x) s) • (C y).energy (q (start K R a₀ b₀ x) s)) T η (answer K R q p M c A Ψ (start K R a₀ b₀ x)))) →
            ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  classical
  obtain ⟨R, R0, hR⟩ := hk.exists_cthickening_subset_open Uo within
  have cB : IsCompact (Metric.cthickening R k) := hk.cthickening
  have k₀B : Metric.cthickening R k₀ ⊆ Metric.cthickening R k := Metric.cthickening_subset_of_subset R sub
  have k₀' : k₀ ⊆ Metric.cthickening R k := (Metric.self_subset_cthickening k₀).trans k₀B
  have kB : k ⊆ Metric.cthickening R k := Metric.self_subset_cthickening k
  obtain ⟨C', N', o', -, sN', alike, at', state⟩ := stand_ins_in Uo o self sN cB hR
  obtain ⟨E, E0, rest⟩ := broken (W := W) o' wide even₀ hk₀ R0
  refine ⟨R, Metric.cthickening R k, R0, cB, hR, fun ρ δ ε T b ρ0 δ0 ε0 T0 => ?_⟩
  have e : Lasts (total fun x => times (C x) (N x)) T k b = Lasts (total fun x => times (C' x) (N' x)) T k b := by
    ext z
    constructor
    · rintro ⟨q, p, y, a, c, stays⟩
      exact ⟨q, p, motion_same (fun s hs => alike _ (kB (stays s hs).1)) y, a, c, stays⟩
    · rintro ⟨q, p, y, a, c, stays⟩
      exact ⟨q, p, motion_same (fun s hs => (alike _ (kB (stays s hs).1)).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩) y, a, c, stays⟩
  have cZ : IsCompact (Near C k₀ ρ δ ∩ Lasts (total fun x => times (C x) (N x)) T k b) := by
    rw [e]
    exact lasts_compact (total_smooth fun x => times_smooth (o' x) (sN' x)) T0 hk b (near_compact o' hk₀ (fun q hq x p => (at' q (k₀' hq) x).2.2 p) ρ0 δ)
  obtain ⟨q, p, M, c, A, all, be, D, D0, few⟩ := places_few Uo many o self sN T0 cZ hk (fun z hz => by
    obtain ⟨q, p, y, a, c, stays⟩ := hz.2
    exact ⟨q, p, y, a, c, fun s hs => (stays s hs).1⟩) R0 hR even₀ wide
  refine ⟨q, p, M, c, A, fun z hz => ⟨(all z hz).1, (all z hz).2.1, tube_near R0 (all z hz).2.2⟩, be, fun η η0 => ⟨max 1 (max (2 * E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * ε)) (2 * D / (η ^ 2 * ε))), le_max_left _ _, fun K hK Ψ cΨ ob a₀ b₀ S hS => ?_⟩⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have k2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have rK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨Ψ', cΨ', same, ob'⟩ := state Ψ cΨ
  have I : ∫ q in Metric.cthickening R k₀, ‖Ψ' q‖ ^ 2 ≤ ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    rw [setIntegral_congr_fun (g := fun q => ‖Ψ q‖ ^ 2) hk₀.cthickening.measurableSet fun u hu => congrArg (fun v => ‖v‖ ^ 2) (same u (k₀B hu))]
    exact setIntegral_mono_set (((cΨ.mono hR).norm.pow 2).integrableOn_compact cB) (Filter.Eventually.of_forall fun q => by positivity) k₀B.eventuallyLE
  have h₁ := rest K K1 Ψ' cΨ' (fun x => obeys_less k₀B (ob' _ subset_rfl K x (ob x))) a₀ b₀ ρ δ δ0 (S.filter fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ) fun x hx => by
    obtain ⟨hx, no⟩ := Finset.mem_filter.mp hx
    obtain ⟨a, m, -⟩ := hS x hx
    exact ⟨a, m, fun h => no ⟨a, m, fun y => ((at' _ (k₀' a) y).2.2 (push K R b₀ x.2)) ▸ h y⟩⟩
  have h₂ := few K K1 Ψ cΨ ob (η * √K) (by positivity) a₀ b₀ (S.filter fun x => ¬start K R a₀ b₀ x ∉ Near C k₀ ρ δ) fun x hx => by
    obtain ⟨hx, i⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, -, j, no⟩ := hS x hx
    have i := not_not.mp i
    rw [mul_div_cancel_right₀ _ rK.ne']
    exact ⟨⟨i, j i⟩, fun f => no ⟨⟨i, j i⟩, f⟩⟩
  have s₁ : ∑ x ∈ S.filter (fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ), heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ E * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun x hx => ?_).trans_le (h₁.trans (mul_le_mul_of_nonneg_left I (by positivity)))
    exact (heft_same R0 K M₀ (fun u hu => same u (k₀B hu)) (z := start K R a₀ b₀ x) (hS x (Finset.mem_filter.mp hx).1).1).symm
  have s₂ : ∑ x ∈ S.filter (fun x => ¬start K R a₀ b₀ x ∉ Near C k₀ ρ δ), heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ D / (η * √K) ^ 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun x hx => ?_).trans_le h₂
    obtain ⟨hx, i⟩ := Finset.mem_filter.mp hx
    have i := not_not.mp i
    exact (heft_is be K R Ψ ⟨i, (hS x hx).2.2.1 i⟩).symm
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => start K R a₀ b₀ x ∉ Near C k₀ ρ δ)]
  refine (add_le_add s₁ s₂).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (two_parts ε0 η0 δ0 K1 k2 k3) (integral_nonneg fun _ => by positivity)

#print axioms heft_same
#print axioms heft_is
#print axioms push_le
#print axioms near_compact
#print axioms others
#print axioms error_mono
#print axioms places_good
#print axioms starts_soon
#print axioms small_parts
#print axioms most_follow
#print axioms lasts_compact
#print axioms most_always
#print axioms broken
#print axioms two_parts
#print axioms most_every
end Mostgood
