import Fromstart
import Manytones
import Familypackets

/- **The errors of all histories together.**

The theorems on time along a history say nothing if the state has almost no answer there. Here no history is chosen. The state is asked about all starts of a grid, and the errors are added up.

**What is proved.** `Z` is a closed and bounded set of starts. A start is a place and a momentum of the heavy variables. For each start there is a history and a packet along it, and they depend continuously on the start (`Familypackets`). The grid has places with the distance `1 / √K` and momenta with the distance `π / (2 R K)`.
1. The squares of the errors against Schrödinger's equation, added up over all starts of the grid in `Z`, are at most `C / K` times the whole of the state near the histories (`sum_errors`). The moment can be chosen separately for each start, so this is also true for the largest error of each start. The state is any continuous state that obeys the equation. The smoothness `n` has to be at least one and a half times the number of heavy variables.
2. So the starts at which the error is larger than `r / √K` times the answer carry together at most `C / r²` of the whole (`few_bad`). The weight of a start is the square of the answer there.

**Why it works.** The error is bounded by what the state says at the start (`Fromstart`). The squares of this, added up over the grid, are at most a number times the whole of the state (`Manytones.all_starts`, from Parseval's equation). There are at most `C K ^ n` starts in `Z`, and the rest of the error of each falls faster than that.

**What this does not show.** The share is one of the whole of the state near the histories, and not of the weight of the starts in `Z`. Starts with larger momenta and histories that end before the time `T` are not in `Z`. The starts of the grid overlap, and the weight is not a probability. A history counts as often as it passes places of the grid. -/
namespace Mostof
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Manystarts Manytones Fromstart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A start of the grid: the place `a₀ + m / √K` and the momentum `k₀ + π n / (2 R K)`, with whole numbers `m i` and `n i`. -/
noncomputable def start (K R : ℝ) (a₀ k₀ : ι → ℝ) (x : (ι → ℤ) × (ι → ℤ)) : (ι → ℝ) × (ι → ℝ) := (spot K a₀ x.1, push K R k₀ x.2)

/-- The families start where they should: the place and the momentum at the start are `z`, and all packets have the same width `M₀` there. -/
def Begins (Z : Set ((ι → ℝ) × (ι → ℝ))) (M₀ : ι → ι → ℂ) (q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ) : Prop :=
  ∀ z ∈ Z, q z 0 = z.1 ∧ p z 0 = z.2 ∧ M z 0 = M₀ ∧ c z 0 = 1 ∧ A z 0 = 0

/-- The weight of the state near each history of the family, squared, is at most a fixed number times the whole of the state. -/
theorem weight_all {L : Law ι W} {T R : ℝ} (R0 : 0 < R) {P : Type*} [TopologicalSpace P] {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} (F : Flows L T Z q p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 0 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → ∀ z ∈ Z, tube T R (q z) ⊆ B → ∀ s ∈ Icc 0 T, weight K R (q z) (M z) (c z) Ψ s ^ 2 ≤ C * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨c₁, hc⟩ := (F.compact.prod isCompact_Icc).exists_bound_of_continuousOn F.number
  obtain ⟨μ, μ0, hμ⟩ := F.held
  refine ⟨c₁ ^ 2 * (2 * R) ^ Fintype.card ι, by positivity, fun K K0 Ψ cΨ B iB z hz inside s hs => ?_⟩
  refine weight_square R0.le K0 (hc (z, s) ⟨hz, hs⟩) (fun x => ?_) cΨ iB fun q hq => inside (in_tube hs hq)
  exact (by positivity : 0 ≤ μ * ∑ i, x i ^ 2).trans (hμ z hz s hs x)

/-- The sum, if the bound for each start and the number of starts are known. -/
theorem add_up {ℓ κ : Type*} [Fintype κ] {G : Finset ℓ} {K : ℝ} (K1 : 1 ≤ K) {n : ℕ} {u : ℓ → ℝ} {b : ℓ → κ → ℝ} {C C₁ C₂ C₃ I : ℝ} (C₂0 : 0 ≤ C₂) (I0 : 0 ≤ I) (each : ∀ x ∈ G, u x ≤ 2 * C ^ 2 / K * ∑ l, b x l + 2 * C ^ 2 / K ^ (n + 1) * (C₂ * I))
    (few : (G.card : ℝ) ≤ C₃ * K ^ n) (words : ∀ l, ∑ x ∈ G, b x l ≤ C₁ * I) : ∑ x ∈ G, u x ≤ (2 * C ^ 2 * (Fintype.card κ * C₁) + 2 * C ^ 2 * (C₃ * C₂)) / K * I := by
  have K0 : 0 < K := by linarith
  have w : ∑ x ∈ G, ∑ l, b x l ≤ Fintype.card κ * C₁ * I := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun l _ => words l).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  calc _ ≤ ∑ x ∈ G, (2 * C ^ 2 / K * ∑ l, b x l + 2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) := Finset.sum_le_sum each
    _ = 2 * C ^ 2 / K * ∑ x ∈ G, ∑ l, b x l + G.card * (2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * C ^ 2 / K * (Fintype.card κ * C₁ * I) + C₃ * K ^ n * (2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp; ring

omit [DecidableEq ι] in
/-- The number of starts of a grid in a closed and bounded set is at most a number times `K ^ n`. -/
theorem few_starts {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {R : ℝ} (R0 : 0 < R) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → (G.card : ℝ) ≤ C * K ^ n := by
  obtain ⟨C₃, C₃0, h₃⟩ := how_many (hZ.image continuous_fst).isBounded (hZ.image continuous_snd).isBounded R0
  refine ⟨C₃, C₃0, fun K K1 a₀ k₀ G hG => ?_⟩
  obtain ⟨fin, le⟩ := h₃ K K1 a₀ k₀
  have sub : (G : Set _) ⊆ {z : (ι → ℤ) × (ι → ℤ) | spot K a₀ z.1 ∈ Prod.fst '' Z ∧ push K R k₀ z.2 ∈ Prod.snd '' Z} := fun x hx => ⟨⟨_, hG x hx, rfl⟩, ⟨_, hG x hx, rfl⟩⟩
  have := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset] at this
  refine ((Nat.cast_le.mpr this).trans le).trans (mul_le_mul_of_nonneg_left ?_ C₃0)
  calc √K ^ (3 * Fintype.card ι) ≤ √K ^ (2 * n) := pow_le_pow_right₀ (Real.one_le_sqrt.mpr K1) many
    _ = K ^ n := by rw [pow_mul, Real.sq_sqrt (by linarith)]

/-- The square of a bound of the form `C / √K * √s + C / √K ^ (n + 1) * √w`. -/
theorem square_bound {K : ℝ} (K0 : 0 < K) {n : ℕ} {a C s w : ℝ} (a0 : 0 ≤ a) (s0 : 0 ≤ s) (w0 : 0 ≤ w) (h : a ≤ C / √K * √s + C / √K ^ (n + 1) * √w) : a ^ 2 ≤ 2 * C ^ 2 / K * s + 2 * C ^ 2 / K ^ (n + 1) * w := by
  refine (pow_le_pow_left₀ a0 h 2).trans ((add_sq_le).trans_eq ?_)
  have p2 : (√K ^ (n + 1)) ^ 2 = K ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt K0.le]
  rw [mul_pow, mul_pow, div_pow, div_pow, p2, Real.sq_sqrt K0.le, Real.sq_sqrt s0, Real.sq_sqrt w0]
  ring

section
variable {L : Law ι W} {n : ℕ} {T R : ℝ} {Z : Set ((ι → ℝ) × (ι → ℝ))} {q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ} {M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ} {c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ} {A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ} {M₀ : ι → ι → ℂ}

/-- What the state says about the content along the history that starts at `z`. -/
noncomputable def answer (K R : ℝ) (q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ) (c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ) (A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ) (Ψ : (ι → ℝ) → W) (z : (ι → ℝ) × (ι → ℝ)) (s : ℝ) : W :=
  told K R (q z) (p z) (M z) (c z) (A z) Ψ s

/-- `φ z` is the content that follows Schrödinger's equation along the history that starts at `z`, and that is at the start what the state says there. -/
def Contents (L : Law ι W) (T : ℝ) (Z : Set ((ι → ℝ) × (ι → ℝ))) (q : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ) (x φ : (ι → ℝ) × (ι → ℝ) → ℝ → W) : Prop :=
  ∀ z ∈ Z, ContinuousOn (φ z) (Icc 0 T) ∧ (∀ s ∈ Ioo 0 T, HasDerivAt (φ z) (-(Complex.I • L.energy (q z s) (φ z s))) s) ∧ φ z 0 = x z 0

omit [DecidableEq ι] in
/-- What the state says at the start with up to `m` distances in front is at most the root of the sum of all squares. -/
theorem start_bound (be : Begins Z M₀ q p M c A) (K : ℝ) (Ψ : (ι → ℝ) → W) {z : (ι → ℝ) × (ι → ℝ)} (hz : z ∈ Z) {m : ℕ} {l : List ι} (hl : l.length ≤ m) :
    ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ 0 l‖ ≤ √(∑ l : Short ι m, ‖begun K R M₀ Ψ z.1 z.2 l.1‖ ^ 2) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be z hz
  rw [begun_is e₁ e₂ e₃ e₄ e₅]
  obtain ⟨g, hg⟩ : ∃ g : Short ι m → ℝ, ∀ l, g l = ‖begun K R M₀ Ψ z.1 z.2 l.1‖ := ⟨_, fun _ => rfl⟩
  have := hg ⟨l, hl⟩
  simp only [← hg]
  rw [← this]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun l => g l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ _))

/-- The square of the error for one start of the grid. -/
theorem one_error (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) :
    ∃ m C C₂, 0 ≤ C ∧ 0 ≤ C₂ ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ z ∈ Z, ∀ t ∈ Icc 0 T,
        ‖answer K R q p M c A Ψ z t - φ z t‖ ^ 2 ≤ 2 * C ^ 2 / K * ∑ l : Short ι m, ‖begun K R M₀ Ψ z.1 z.2 l.1‖ ^ 2 + 2 * C ^ 2 / K ^ (n + 1) * (C₂ * ∫ q in B, ‖Ψ q‖ ^ 2) := by
  obtain ⟨m, C, C0, main⟩ := from_start ch cr T0 e0 he self
  obtain ⟨C₂, C₂0, h₂⟩ := weight_all R0 F
  refine ⟨m, C, C₂, C0, C₂0, fun K K1 Ψ cΨ B iB inside φ hφ z hz t ht => ?_⟩
  have I0 : 0 ≤ ∫ q in B, ‖Ψ q‖ ^ 2 := integral_nonneg fun q => by positivity
  have K0 : 0 < K := by linarith
  obtain ⟨f₁, f₂, f₃⟩ := hφ z hz
  have w1 : ∀ s ∈ Icc 0 T, weight K R (q z) (M z) (c z) Ψ s ≤ √(C₂ * ∫ q in B, ‖Ψ q‖ ^ 2) := fun s hs => Real.le_sqrt_of_sq_le (h₂ K K0.le Ψ cΨ B iB z hz (inside z hz).1 s hs)
  have a := main K K1 Ψ cΨ z hz (inside z hz).2 _ w1 _ (Real.sqrt_nonneg _) (fun l hl => start_bound be K Ψ hz hl) (φ z) f₁ f₂ f₃ t ht
  exact square_bound K0 (norm_nonneg _) (Finset.sum_nonneg fun l _ => sq_nonneg _) (by positivity) a

/-- **The errors of all starts together.** The square of the error, added up over the starts of a grid, is at most a number over `K` times the whole of the state. The moment may be chosen separately for each start. -/
theorem sum_errors [CompleteSpace W] (many : 3 * Fintype.card ι ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → ∀ t : (ι → ℤ) × (ι → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
        ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2 ≤ C / K * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨m, C, C₂, C0, C₂0, one⟩ := one_error T0 R0 ch cr F be e0 he self
  obtain ⟨C₁, C₁0, h₁⟩ := all_starts (W := W) wide R0 m
  obtain ⟨C₃, C₃0, h₃⟩ := few_starts many R0 F.compact
  refine ⟨2 * C ^ 2 * (Fintype.card (Short ι m) * C₁) + 2 * C ^ 2 * (C₃ * C₂), by positivity, fun K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG t ht => ?_⟩
  refine add_up K1 C₂0 (integral_nonneg fun q => by positivity) (fun x hx => one K K1 Ψ cΨ B iB inside φ hφ _ (hG x hx) _ (ht x hx)) (h₃ K K1 a₀ k₀ G hG) fun l => ?_
  refine h₁ K K1 Ψ cΨ a₀ k₀ G B mB iB (fun x hx q' hq => ?_) l.1 l.2
  refine (inside _ (hG x hx)).1 (in_tube ⟨le_rfl, T0⟩ ?_)
  rw [(be _ (hG x hx)).1]
  exact hq
end

omit [InnerProductSpace ℂ W] in
/-- **Few starts fail.** The starts of the grid from which the content does not follow Schrödinger's equation with the relative error `r / √K` carry at most the share `C / r²` of the state. -/
theorem few_bad {ℓ : Type*} {K C I r : ℝ} (K0 : 0 < K) (r0 : 0 < r) {G : Finset ℓ} {T : ℝ} {x φ : ℓ → ℝ → W} (sum : ∀ t : ℓ → ℝ, (∀ j ∈ G, t j ∈ Icc 0 T) → ∑ j ∈ G, ‖x j (t j) - φ j (t j)‖ ^ 2 ≤ C / K * I) (T0 : 0 ≤ T)
    {H : Finset ℓ} (sub : H ⊆ G) (bad : ∀ j ∈ H, ∃ t ∈ Icc 0 T, r / √K * ‖x j 0‖ < ‖x j t - φ j t‖) : ∑ j ∈ H, ‖x j 0‖ ^ 2 ≤ C / r ^ 2 * I := by
  classical
  choose! t ht using bad
  have s := sum (fun j => if j ∈ H then t j else 0) fun j _ => by
    beta_reduce
    split_ifs with h
    · exact (ht j h).1
    · exact ⟨le_rfl, T0⟩
  have rK := Real.sqrt_pos.mpr K0
  have one : r ^ 2 / K * ∑ j ∈ H, ‖x j 0‖ ^ 2 ≤ C / K * I := by
    refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans s)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    beta_reduce
    rw [if_pos hj]
    have := pow_le_pow_left₀ (by positivity) (ht j hj).2.le 2
    rwa [mul_pow, div_pow, Real.sq_sqrt K0.le] at this
  have := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ K / r ^ 2)
  refine (Eq.trans_le ?_ this).trans_eq ?_
  · field_simp
  · field_simp

/-- **The content follows Schrödinger's equation with the relative error `η`.** `x s` is what the state says about the content at the moment `s` of a history, and `H s` is the energy of the content there. There is a solution `φ` of Schrödinger's equation with this energy that starts with the answer, and the answer stays near it for the time `T`. The distance is at most `η` times the size of the answer. -/
def Schrodinger (H : ℝ → W →L[ℂ] W) (T η : ℝ) (x : ℝ → W) : Prop :=
  ∃ φ : ℝ → W, ContinuousOn φ (Icc 0 T) ∧ (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s) ∧ φ 0 = x 0 ∧ ∀ t ∈ Icc 0 T, ‖x t - φ t‖ ≤ η * ‖x 0‖

#print axioms weight_all
#print axioms add_up
#print axioms few_starts
#print axioms square_bound
#print axioms start_bound
#print axioms one_error
#print axioms sum_errors
#print axioms few_bad
end Mostof
