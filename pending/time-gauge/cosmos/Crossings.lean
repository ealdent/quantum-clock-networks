import Mostof
import Strongweak

/- **Counting each history once: the flow through a surface.**

`Mostof.sum_errors` counts the starts of a grid in a whole region of the heavy variables. A history that stays in the region for a time `T` passes many places of such a grid, so it is counted about `T` times its speed. Here the places of the grid lie on one surface `q o = c₀`, and a start counts with the rate `|speed o|` at which its history crosses this surface. So each history is counted once.

**What is proved.**

1. *Few bad histories, counted by the flow* (`sum_crossings`, `flow_errors`, `few_bad_crossings`, `bad_share`). For the starts of a grid whose places lie on the surface and which lie in the closed and bounded set `Z`, the squares of the errors against Schrödinger's equation add up to at most `C / K * (layer + whole / K ^ j)`. Here `layer = ∫_B exp (-(μ / 4) K (q o - c₀)²) ‖Ψ q‖²` is the weight of the state in a layer of the thickness `1 / √K` at the surface, `whole = ∫_B ‖Ψ‖²`, and `j` is any number with `3 N + 2 j ≤ 2 n`. The starts with a relative error above `r / √K` carry a flow `∑ |speed o| ‖told 0‖²` of at most `C / r² * (layer + whole / K ^ j)`.

2. *The flow of the histories is the flow of the state* (`momentum_sum`, `flow_frozen`, `flow_is`, `flow_through`, `flow_surface`). For every state with continuous slopes, with no equation asked, and a width `M₀` without a real part: at one place `a`, the sum over all momenta of the grid of `speed o * ‖begun‖²` exists and is `(4 R) ^ N * ∫ window (q - a) * flow o q` up to `C / √K * ∫ window (q - a) (1 + K |q - a|²) size q`. Here `flow o = ∑ G o j K⁻¹ Im ⟨Ψ, ∂ⱼ Ψ⟩ + b o ‖Ψ‖²`, `window = exp (-K hold) cut²` is the square of the packet and `size = ‖Ψ‖² + ∑ ‖K⁻¹ ∂ⱼ Ψ‖²`. With the metric and the shift of the place `a` in the flow there is no error at all. Added up over the places on the surface the error is at most `C / √K * ∫_B bell * size`. In words: the weight of the histories that cross the surface forward minus the weight of those that cross it backward is the flow of the state through the surface, averaged over a layer of the thickness `1 / √K`.

3. *What is kept* (`flow_kept`, `norm_kept`, `sizes_kept`). If the state solves the usual equation with real coefficients in the order `∂ᵢ (G ∂ⱼ)` and a self-adjoint energy of the content, the slopes of the flow add up to zero at each point. And the size of what the state says along a history is the same at all its moments up to `C / √K`, in the sense of point 1.

**What this does not show.** The flow in point 1 is counted without sign, the flow in point 2 with sign. No lower bound of the flow without sign by the layer is proved, and there is none in general: a state whose momenta lie along the surface has a layer and no flow. So "at most the share `C / r²`" holds only for states whose flow through the surface is of the order of the layer (`bad_share` says this with a number `D`). Point 1 needs the momenta in a bounded set, point 2 adds up all momenta of the grid. That the slopes of the flow add up to zero is shown at each point only; the theorem that the flow through a surface is then the same for all surfaces with the same edge is not in the library that is built here and is not proved. Nothing is said about packets that are made new at a second surface. -/
namespace Crossings
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Historywave Anylaw Anyhistory Anyevolution Anypart Manystarts Manytones Fromstart Mostof Strongweak

/-! ### The errors of the starts on a surface -/

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The bell across the surface `q o = c₀`: it is one on the surface and falls off at the distance `1 / √(μ K)`. -/
noncomputable def bell (μ K c₀ : ℝ) (o : ι) (q : ι → ℝ) : ℝ := Real.exp (-(μ * K * (q o - c₀) ^ 2))

omit [Fintype ι] in
theorem bell_cont (μ K c₀ : ℝ) (o : ι) : Continuous (bell μ K c₀ o) := by unfold bell; fun_prop

omit [Fintype ι] in
theorem bell_pos (μ K c₀ : ℝ) (o : ι) (q : ι → ℝ) : 0 < bell μ K c₀ o q := Real.exp_pos _

omit [Fintype ι] in
theorem bell_le {μ K : ℝ} (μ0 : 0 ≤ μ) (K0 : 0 ≤ K) (c₀ : ℝ) (o : ι) (q : ι → ℝ) : bell μ K c₀ o q ≤ 1 := by
  rw [bell, Real.exp_le_one_iff, neg_nonpos]
  positivity

omit [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- What can be integrated on a set can be integrated there under the bell. -/
theorem bell_int {μ K : ℝ} (μ0 : 0 ≤ μ) (K0 : 0 ≤ K) (c₀ : ℝ) (o : ι) {X : (ι → ℝ) → ℝ} (cX : Continuous X) (X0 : ∀ q, 0 ≤ X q) {B : Set (ι → ℝ)} (iB : IntegrableOn X B) :
    IntegrableOn (fun q => bell μ K c₀ o q * X q) B := by
  have := bell_cont μ K c₀ o
  refine Integrable.mono' iB (by fun_prop : Continuous fun q => bell μ K c₀ o q * X q).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bell_pos _ _ _ _ _).le (X0 q))]
  exact mul_le_of_le_one_left (X0 q) (bell_le μ0 K0 c₀ o q)

/-- **All places on the surface.** At each point the squares of the packets at the places of the grid that lie on the surface `q o = a₀ o` add up to at most a fixed number times the bell across the surface. -/
theorem surface_places {M₀ : ι → ι → ℂ} {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (o : ι) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (q a₀ : ι → ℝ) (F : Finset (ι → ℤ)), (∀ m ∈ F, m o = 0) → ∀ l : List ι, l.length = n →
      ∑ m ∈ F, front K l (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) ≤ C * bell (μ / 4) K (a₀ o) o q := by
  obtain ⟨C, C0, hC⟩ := bells (ι := ι) (b := μ / 4) (by positivity)
  refine ⟨n.factorial * (2 / μ) ^ n * C, by positivity, fun K K1 q a₀ F hF l hl => ?_⟩
  have K0 : 0 < K := by linarith
  calc _ ≤ ∑ m ∈ F, n.factorial * (2 / μ) ^ n * (bell (μ / 4) K (a₀ o) o q * Real.exp (-(μ / 4 * far fun i => √K * (q i - a₀ i) - m i))) := Finset.sum_le_sum fun m hm => by
        have h := mul_le_mul_of_nonneg_left (low (q - spot K a₀ m)) K0.le
        have a : front K l (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) ≤ n.factorial * (2 / μ) ^ n * Real.exp (-(μ / 2 * (K * far (q - spot K a₀ m)))) :=
          le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)) (front_bell n μ0 K0.le hl (q - spot K a₀ m))
        refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have one : K * (q o - a₀ o) ^ 2 ≤ K * far (q - spot K a₀ m) := by
          rw [far_spot K0, far]
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (√K * (q i - a₀ i) - m i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ o))
          simp only [hF m hm, Int.cast_zero, sub_zero, mul_pow, Real.sq_sqrt K0.le]
        have two := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ μ / 4)
        rw [bell, ← Real.exp_add, ← far_spot K0]
        exact Real.exp_le_exp.mpr (by linarith)
    _ = n.factorial * (2 / μ) ^ n * bell (μ / 4) K (a₀ o) o q * ∑ m ∈ F, Real.exp (-(μ / 4 * far fun i => √K * (q i - a₀ i) - m i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ n.factorial * (2 / μ) ^ n * bell (μ / 4) K (a₀ o) o q * C := mul_le_mul_of_nonneg_left (hC _ F) (mul_nonneg (by positivity) (bell_pos _ _ _ _ _).le)
    _ = _ := by ring

/-- **All starts on the surface together.** What the packets with finitely many starts of the grid say, squared and added up, is at most a fixed number times the weight of the state under the bell across the surface, if all the places lie on the surface `q o = a₀ o`. -/
theorem surface_starts [CompleteSpace W] {M₀ : ι → ι → ℂ} {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) {R : ℝ} (R0 : 0 < R) (o : ι) (m₀ : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B →
      (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) → (∀ z ∈ F, z.1 o = 0) → ∀ l : List ι, l.length ≤ m₀ →
        ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) l‖ ^ 2 ≤ C * ∫ q in B, bell (μ / 4) K (a₀ o) o q * ‖Ψ q‖ ^ 2 := by
  classical
  choose C C0 hC using fun n => surface_places μ0 low o n
  refine ⟨(4 * R) ^ Fintype.card ι * ∑ n ∈ Finset.range (m₀ + 1), C n, mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => C0 n), fun K K1 Ψ cΨ a₀ k₀ F B mB iB inside flat l hl => ?_⟩
  have K0 : 0 ≤ K := by linarith
  have most : C l.length ≤ ∑ n ∈ Finset.range (m₀ + 1), C n := Finset.single_le_sum (fun n _ => C0 n) (Finset.mem_range.mpr (by omega))
  have pair : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun z hz => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have on' : ∀ m ∈ F.image Prod.fst, m o = 0 := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    exact flat z hz
  have inB : ∀ m ∈ F.image Prod.fst, ∫ q, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 = ∫ q in B, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    rw [share_out R0 K M₀ l (le_of_not_ge fun h => hq (inside z hz h)), zero_mul]
  have iL := bell_int (by positivity : 0 ≤ μ / 4) K0 (a₀ o) o (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2) (fun q => by positivity) iB
  calc _ ≤ ∑ z ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) l‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg pair fun _ _ _ => by positivity
    _ = ∑ m ∈ F.image Prod.fst, ∑ n ∈ F.image Prod.snd, ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) l‖ ^ 2 := Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ F.image Prod.fst, (4 * R) ^ Fintype.card ι * ∫ q in B, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := Finset.sum_le_sum fun m hm => by
        rw [← inB m hm]
        exact sum_le_hasSum _ (fun _ _ => by positivity) (all_momenta K1 R0 M₀ cΨ (spot K a₀ m) k₀ l)
    _ = (4 * R) ^ Fintype.card ι * ∫ q in B, ∑ m ∈ F.image Prod.fst, share K R M₀ l (q - spot K a₀ m) * ‖Ψ q‖ ^ 2 := by
        rw [← Finset.mul_sum, integral_finset_sum _ fun m _ => (share_int R0 K M₀ l _ cΨ).integrableOn]
    _ ≤ (4 * R) ^ Fintype.card ι * ∫ q in B, (∑ n ∈ Finset.range (m₀ + 1), C n) * (bell (μ / 4) K (a₀ o) o q * ‖Ψ q‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finset_sum _ fun m _ => (share_int R0 K M₀ l _ cΨ).integrableOn) (iL.const_mul _) fun q => ?_) (by positivity)
        beta_reduce
        rw [← Finset.sum_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun m _ => ?_) ((hC _ K K1 q a₀ (F.image Prod.fst) on' l rfl).trans (mul_le_mul_of_nonneg_right most (bell_pos _ _ _ _ _).le))) (by positivity)
        rw [share]
        have c1 : cut R (far (q - spot K a₀ m)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (cut_le R _).1
        exact mul_le_of_le_one_right (by positivity) c1
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-- The sum, if the bound for each start and the number of starts are known, with the weight `Y` under the bell for the first part. -/
theorem add_layer {ℓ κ : Type*} [Fintype κ] {G : Finset ℓ} {K : ℝ} (K1 : 1 ≤ K) {n j : ℕ} (jn : j ≤ n) {u : ℓ → ℝ} {b : ℓ → κ → ℝ} {C C₁ C₂ C₃ I Y : ℝ} (C₁0 : 0 ≤ C₁) (C₂0 : 0 ≤ C₂) (C₃0 : 0 ≤ C₃) (I0 : 0 ≤ I) (Y0 : 0 ≤ Y)
    (each : ∀ x ∈ G, u x ≤ 2 * C ^ 2 / K * ∑ l, b x l + 2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) (few : (G.card : ℝ) ≤ C₃ * K ^ (n - j)) (words : ∀ l, ∑ x ∈ G, b x l ≤ C₁ * Y) :
    ∑ x ∈ G, u x ≤ (2 * C ^ 2 * (Fintype.card κ * C₁) + 2 * C ^ 2 * (C₃ * C₂)) / K * (Y + I / K ^ j) := by
  have K0 : 0 < K := by linarith
  have w : ∑ x ∈ G, ∑ l, b x l ≤ Fintype.card κ * C₁ * Y := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun l _ => words l).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  have e : K ^ (n + 1) = K ^ (n - j) * K ^ j * K := by rw [← pow_add, Nat.sub_add_cancel jn, pow_succ]
  have x0 : 0 ≤ 2 * C ^ 2 * (Fintype.card κ * C₁) / K := by positivity
  have z0 : 0 ≤ 2 * C ^ 2 * (C₃ * C₂) / K := by positivity
  have i0 : 0 ≤ I / K ^ j := by positivity
  calc _ ≤ ∑ x ∈ G, (2 * C ^ 2 / K * ∑ l, b x l + 2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) := Finset.sum_le_sum each
    _ = 2 * C ^ 2 / K * ∑ x ∈ G, ∑ l, b x l + G.card * (2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * C ^ 2 / K * (Fintype.card κ * C₁ * Y) + C₃ * K ^ (n - j) * (2 * C ^ 2 / K ^ (n + 1) * (C₂ * I)) := by gcongr
    _ = 2 * C ^ 2 * (Fintype.card κ * C₁) / K * Y + 2 * C ^ 2 * (C₃ * C₂) / K * (I / K ^ j) := by rw [e]; field_simp
    _ ≤ _ := by rw [add_div, add_mul, mul_add, mul_add]; nlinarith [mul_nonneg x0 i0, mul_nonneg z0 Y0]
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {L : Law ι W} {n : ℕ} {T R : ℝ} {Z : Set ((ι → ℝ) × (ι → ℝ))} {q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ} {M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ} {c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ} {A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ} {M₀ : ι → ι → ℂ}

/-- The weight of the state in a layer at the surface `q o = c₀`, with the thickness `1 / √(μ K)`. -/
noncomputable def layer (μ K c₀ : ℝ) (o : ι) (B : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) : ℝ := ∫ q in B, bell μ K c₀ o q * ‖Ψ q‖ ^ 2

omit [DecidableEq ι] [InnerProductSpace ℂ W] in
theorem layer_nonneg (μ K c₀ : ℝ) (o : ι) (B : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) : 0 ≤ layer μ K c₀ o B Ψ :=
  integral_nonneg fun q => mul_nonneg (bell_pos _ _ _ _ _).le (by positivity)

/-- **The errors of all starts on a surface together.** Take the starts of a grid whose places lie on the surface `q o = a₀ o`. The square of the error against Schrödinger's equation, added up over these starts, is at most a number over `K` times the weight of the state in a layer of the thickness `1 / √K` at the surface, and the whole of the state over `K ^ j`. The moment may be chosen separately for each start. -/
theorem sum_crossings [CompleteSpace W] {j : ℕ} (many : 3 * Fintype.card ι + 2 * j ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A)
    {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) (o : ι) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → (∀ x ∈ G, x.1 o = 0) → ∀ t : (ι → ℤ) × (ι → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
        ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2 ≤ C / K * (layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j) := by
  obtain ⟨m, C, C₂, C0, C₂0, one⟩ := one_error T0 R0 ch cr F be e0 he self
  obtain ⟨C₁, C₁0, h₁⟩ := surface_starts (W := W) μ0 low R0 o m
  obtain ⟨C₃, C₃0, h₃⟩ := few_starts (n := n - j) (by omega) R0 F.compact
  refine ⟨2 * C ^ 2 * (Fintype.card (Short ι m) * C₁) + 2 * C ^ 2 * (C₃ * C₂), by positivity, fun K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat t ht => ?_⟩
  refine add_layer K1 (by omega) C₁0 C₂0 C₃0 (integral_nonneg fun q => by positivity) (layer_nonneg _ _ _ _ _ _) (fun x hx => one K K1 Ψ cΨ B iB inside φ hφ _ (hG x hx) _ (ht x hx)) (h₃ K K1 a₀ k₀ G hG) fun l => ?_
  refine h₁ K K1 Ψ cΨ a₀ k₀ G B mB iB (fun x hx q' hq => ?_) flat l.1 l.2
  refine (inside _ (hG x hx)).1 (in_tube ⟨le_rfl, T0⟩ ?_)
  rw [(be _ (hG x hx)).1]
  exact hq

/-- **The same with the rate of crossing as the weight.** Each start counts with the rate `|speed o|` at which its history crosses the surface. -/
theorem flow_errors [CompleteSpace W] {j : ℕ} (many : 3 * Fintype.card ι + 2 * j ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A)
    {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) (o : ι)
    {S : ℝ} (hS : ∀ z ∈ Z, |speed L z.2 z.1 o| ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → (∀ x ∈ G, x.1 o = 0) → ∀ t : (ι → ℤ) × (ι → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
        ∑ x ∈ G, |speed L (start K R a₀ k₀ x).2 (start K R a₀ k₀ x).1 o| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2
          ≤ C / K * (layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j) := by
  obtain ⟨C, C0, h⟩ := sum_crossings many T0 R0 ch cr F μ0 low be e0 he self o
  refine ⟨|S| * C, by positivity, fun K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat t ht => ?_⟩
  have := h K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat t ht
  calc _ ≤ ∑ x ∈ G, |S| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2 := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ((hS _ (hG x hx)).trans (le_abs_self S)) (sq_nonneg _)
    _ ≤ |S| * (C / K * (layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j)) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left this (abs_nonneg S)
    _ = _ := by ring

/-- **Few bad histories, counted by the flow.** Each start on the surface `q o = a₀ o` counts with the flow `|speed o| ‖told 0‖²`: the rate at which its history crosses the surface times the size of what the state says there. The starts whose content does not follow Schrödinger's equation with the relative error `r / √K` have together a flow of at most `C / r²` times the weight of the state in a layer of the thickness `1 / √K` at the surface, and the whole of the state over `K ^ j`. -/
theorem few_bad_crossings [CompleteSpace W] {j : ℕ} (many : 3 * Fintype.card ι + 2 * j ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A)
    {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) (o : ι)
    {S : ℝ} (hS : ∀ z ∈ Z, |speed L z.2 z.1 o| ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → (∀ x ∈ G, x.1 o = 0) → ∀ r, 0 < r → ∀ H ⊆ G,
        (∀ x ∈ H, ∃ t ∈ Icc 0 T, r / √K * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ < ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) t - φ (start K R a₀ k₀ x) t‖) →
          ∑ x ∈ H, |speed L (start K R a₀ k₀ x).2 (start K R a₀ k₀ x).1 o| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 ≤ C / r ^ 2 * (layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j) := by
  obtain ⟨C, C0, h⟩ := sum_crossings many T0 R0 ch cr F μ0 low be e0 he self o
  refine ⟨|S| * C, by positivity, fun K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat r r0 H sub bad => ?_⟩
  have b := few_bad (K := K) (C := C) (I := layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j) (by linarith) r0 (G := G) (T := T) (x := fun x => answer K R q p M c A Ψ (start K R a₀ k₀ x)) (φ := fun x => φ (start K R a₀ k₀ x))
    (fun t ht => h K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat t ht) T0 sub bad
  calc _ ≤ ∑ x ∈ H, |S| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ((hS _ (hG x (sub hx))).trans (le_abs_self S)) (sq_nonneg _)
    _ ≤ |S| * (C / r ^ 2 * (layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j)) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left b (abs_nonneg S)
    _ = _ := by ring

/-- **The same as a share.** If the weight of the state in the layer, and the whole of the state over `K ^ j`, are at most `D` times the flow of all starts of the grid on the surface, counted without sign, then the bad starts carry at most the share `C D / r²` of this flow. -/
theorem bad_share [CompleteSpace W] {j : ℕ} (many : 3 * Fintype.card ι + 2 * j ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A)
    {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) (o : ι)
    {S : ℝ} (hS : ∀ z ∈ Z, |speed L z.2 z.1 o| ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → (∀ x ∈ G, x.1 o = 0) → ∀ r, 0 < r → ∀ H ⊆ G,
        (∀ x ∈ H, ∃ t ∈ Icc 0 T, r / √K * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ < ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) t - φ (start K R a₀ k₀ x) t‖) →
          ∀ D, layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j ≤ D * ∑ x ∈ G, |speed L (start K R a₀ k₀ x).2 (start K R a₀ k₀ x).1 o| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 →
            ∑ x ∈ H, |speed L (start K R a₀ k₀ x).2 (start K R a₀ k₀ x).1 o| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2
              ≤ C * D / r ^ 2 * ∑ x ∈ G, |speed L (start K R a₀ k₀ x).2 (start K R a₀ k₀ x).1 o| * ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 := by
  obtain ⟨C, C0, h⟩ := few_bad_crossings many T0 R0 ch cr F μ0 low be e0 he self o hS
  refine ⟨C, C0, fun K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat r r0 H sub bad D hD => ?_⟩
  refine (h K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat r r0 H sub bad).trans ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq ?_)
  ring

omit [DecidableEq ι] in
/-- The rate of crossing is bounded on a closed and bounded set of starts, if the metric and the shift are continuous. -/
theorem speed_le (hZ : IsCompact Z) (o : ι) (cG : ∀ j, Continuous fun q => L.metric q o j) (cb : Continuous fun q => L.shift q o) : ∃ S, 0 ≤ S ∧ ∀ z ∈ Z, |speed L z.2 z.1 o| ≤ S := by
  have cs : Continuous fun z : (ι → ℝ) × (ι → ℝ) => speed L z.2 z.1 o := by
    unfold speed
    exact (continuous_finset_sum _ fun j _ => ((cG j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)).add (cb.comp continuous_fst)
  obtain ⟨S, hS⟩ := hZ.exists_bound_of_continuousOn cs.continuousOn
  exact ⟨|S|, abs_nonneg S, fun z hz => (hS z hz).trans (le_abs_self S)⟩
end

/-! ### The tones of a slope and the momenta at one place -/

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The tone with the numbers `n` of a function. -/
noncomputable def tone (δ : ℝ) (n : ι → ℤ) (f : (ι → ℝ) → W) : W := ∫ x, ripple δ n x • f x

omit [CompleteSpace W] in
theorem tone_int {δ : ℝ} {a : ι → ℝ} (n : ι → ℤ) {f : (ι → ℝ) → W} (fc : Continuous f) (zf : ∀ x, (∃ i, δ < |x i - a i|) → f x = 0) : Integrable fun x => ripple δ n x • f x :=
  box_integrable ((ripple_cont δ n).smul fc) fun x hx => by rw [zf x hx, smul_zero]

/-- **The tones of two pieces in a box.** The products of the tones of two continuous functions that are zero outside the box add up to the whole of the product of the functions. Only the real part is needed here. -/
theorem two_tones {δ : ℝ} (δ0 : 0 < δ) {a : ι → ℝ} {f h : (ι → ℝ) → W} (fc : Continuous f) (hc : Continuous h) (zf : ∀ x, (∃ i, δ < |x i - a i|) → f x = 0) (zh : ∀ x, (∃ i, δ < |x i - a i|) → h x = 0) :
    HasSum (fun n : ι → ℤ => (⟪tone δ n f, tone δ n h⟫_ℂ).re) ((4 * δ) ^ Fintype.card ι * ∫ x, (⟪f x, h x⟫_ℂ).re) := by
  have key : ∀ x y : W, (⟪x, y⟫_ℂ).re = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := fun x y => by
    have a := @norm_add_sq ℂ W _ _ _ x y
    have b := @norm_sub_sq ℂ W _ _ _ x y
    simp only [RCLike.re_to_complex] at a b
    linarith
  have p := all_tones δ0 (a := a) (f := fun x => f x + h x) (fc.add hc) fun x hx => by beta_reduce; rw [zf x hx, zh x hx, add_zero]
  have m := all_tones δ0 (a := a) (f := fun x => f x - h x) (fc.sub hc) fun x hx => by beta_reduce; rw [zf x hx, zh x hx, sub_zero]
  have tp : ∀ n : ι → ℤ, ∫ x, ripple δ n x • (f x + h x) = tone δ n f + tone δ n h := fun n => by
    simp only [smul_add]
    exact integral_add (tone_int n fc zf) (tone_int n hc zh)
  have tm : ∀ n : ι → ℤ, ∫ x, ripple δ n x • (f x - h x) = tone δ n f - tone δ n h := fun n => by
    simp only [smul_sub]
    exact integral_sub (tone_int n fc zf) (tone_int n hc zh)
  change HasSum (fun n : ι → ℤ => ‖∫ x, ripple δ n x • (f x + h x)‖ ^ 2) _ at p
  change HasSum (fun n : ι → ℤ => ‖∫ x, ripple δ n x • (f x - h x)‖ ^ 2) _ at m
  simp only [tp, tm] at p m
  have i2 : ∀ {g : (ι → ℝ) → W}, Continuous g → (∀ x, (∃ i, δ < |x i - a i|) → g x = 0) → Integrable fun x => ‖g x‖ ^ 2 := fun gc zg => box_integrable (by fun_prop) fun x hx => by rw [zg x hx, norm_zero, zero_pow two_ne_zero]
  have e : ∫ x, (⟪f x, h x⟫_ℂ).re = ((∫ x, ‖f x + h x‖ ^ 2) - ∫ x, ‖f x - h x‖ ^ 2) / 4 := by
    simp only [key]
    rw [integral_div, integral_sub (i2 (fc.add hc) fun x hx => by rw [zf x hx, zh x hx, add_zero]) (i2 (fc.sub hc) fun x hx => by rw [zf x hx, zh x hx, sub_zero])]
  have s := (p.sub m).div_const 4
  rw [e, show (fun n : ι → ℤ => (⟪tone δ n f, tone δ n h⟫_ℂ).re) = fun n => (‖tone δ n f + tone δ n h‖ ^ 2 - ‖tone δ n f - tone δ n h‖ ^ 2) / 4 from funext fun n => key _ _]
  convert s using 1
  ring

/-- The slope of one wave of the grid in the direction `j`. -/
theorem ripple_slope [DecidableEq ι] (δ : ℝ) (n : ι → ℤ) (j : ι) : Slope (along j) (ripple δ n) fun x => -(Complex.I * (Real.pi / (2 * δ) : ℝ) * n j) * ripple δ n x := fun q => by
  have lin : ∀ i, HasDerivAt (fun t : ℝ => (n i : ℂ) * ((q + t • along j) i : ℝ)) ((n i : ℂ) * (along j i : ℝ)) 0 := fun i => by
    have a : HasDerivAt (fun t : ℝ => (q + t • along j) i) (along j i) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (along j i)).const_add (q i)
      simpa using this
    exact a.ofReal_comp.const_mul _
  have s := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => lin i
  have e := ((s.const_mul (Complex.I * (Real.pi / (2 * δ) : ℝ))).neg).cexp
  have o : ∑ i, (n i : ℂ) * ((along j i : ℝ) : ℂ) = n j := by
    rw [← only (fun i => (n i : ℂ)) j]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [Pi.neg_apply, zero_smul, add_zero] at e
  rw [o] at e
  refine e.congr_deriv ?_
  simp only [ripple]
  ring

/-- **The tone of a slope.** The tone of the slope of a function in the direction `j` is the tone of the function times `i π n j / (2 δ)`. -/
theorem tone_slope [DecidableEq ι] {δ : ℝ} {a : ι → ℝ} {f f' : (ι → ℝ) → W} (fc : Continuous f) (fc' : Continuous f') (zf : ∀ x, (∃ i, δ < |x i - a i|) → f x = 0) (zf' : ∀ x, (∃ i, δ < |x i - a i|) → f' x = 0)
    (j : ι) (d : Slope (along j) f f') (n : ι → ℤ) : tone δ n f' = (Complex.I * (Real.pi / (2 * δ) : ℝ) * n j) • tone δ n f := by
  have out : ∀ x ∉ univ.pi fun i : ι => Icc (a i - δ) (a i + δ), ∃ i, δ < |x i - a i| := fun x hx => by
    by_contra hh
    push_neg at hh
    exact hx fun i _ => by have := abs_le.1 (hh i); exact ⟨by linarith, by linarith⟩
  have rc := ripple_cont δ n
  have key := no_slope (e := along j) (isCompact_univ_pi fun i => isCompact_Icc (a := a i - δ) (b := a i + δ)) (f := fun x => ripple δ n x • f x) (f' := fun x => (-(Complex.I * (Real.pi / (2 * δ) : ℝ) * n j) * ripple δ n x) • f x + ripple δ n x • f' x)
    (by fun_prop) (by fun_prop) (fun x hx => by simp [zf x (out x hx)]) (fun x hx => by simp [zf x (out x hx), zf' x (out x hx)]) fun x => by
      refine ((ripple_slope δ n j x).smul (d x)).congr_deriv ?_
      simp only [zero_smul, add_zero]
      abel
  have i₁ : Integrable fun x => (-(Complex.I * (Real.pi / (2 * δ) : ℝ) * n j) * ripple δ n x) • f x := by
    simp only [mul_smul]
    exact (tone_int n fc zf).smul (-(Complex.I * (Real.pi / (2 * δ) : ℝ) * n j))
  rw [integral_add i₁ (tone_int n fc' zf')] at key
  simp only [mul_smul] at key
  rw [integral_smul] at key
  have := eq_neg_of_add_eq_zero_right key
  rw [tone, this, ← neg_smul, neg_neg, tone]

/-- The packet one looks with at the place `a` with the momentum `k`, without distances in front. -/
noncomputable def glass (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (q : ι → ℝ) : ℂ := wave K R 1 0 k (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a)
/-- Its slope in the direction `j`. -/
noncomputable def glass₁ (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (j : ι) (q : ι → ℝ) : ℂ := wave₁ K R 1 0 k (fun i j => (starRingEnd ℂ) (M₀ i j)) j (q - a)
/-- The square of the size of the packet at the distance `x` from its middle: `exp (-K hold) cut²`. -/
noncomputable def window (K R : ℝ) (M₀ : ι → ι → ℂ) (x : ι → ℝ) : ℝ := Real.exp (-(K * hold M₀ x)) * cut R (far x) ^ 2

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem lens_nil (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (q : ι → ℝ) : lens K R M₀ a k [] q = glass K R M₀ a k q := by
  rw [lens, front_nil, glass, Complex.ofReal_one, one_mul]

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem glass_cont (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) : Continuous (glass K R M₀ a k) :=
  (wave_cont (ι := ι) K R).comp (f := fun q : ι → ℝ => ((1 : ℂ), (0 : ℝ), k, (fun i j => (starRingEnd ℂ) (M₀ i j)), q - a)) (by fun_prop)

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem glass₁_cont (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (j : ι) : Continuous (glass₁ K R M₀ a k j) :=
  (wave₁_cont (ι := ι) K R j).comp (f := fun q : ι → ℝ => ((1 : ℂ), (0 : ℝ), k, (fun i j => (starRingEnd ℂ) (M₀ i j)), q - a)) (by fun_prop)

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- Outside the box the packet and its slope are zero. -/
theorem glass_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (j : ι) {q : ι → ℝ} (h : ∃ i, R < |q i - a i|) : glass K R M₀ a k q = 0 ∧ glass₁ K R M₀ a k j q = 0 := by
  obtain ⟨z, z₁, -⟩ := cut_far R0 (box_far R0 (x := q - a) h)
  exact ⟨by simp [glass, wave, z], by simp [glass₁, wave₁, side, z, z₁]⟩

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem glass_slope [DecidableEq ι] (K R : ℝ) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) (a k : ι → ℝ) (j : ι) : Slope (along j) (glass K R M₀ a k) (glass₁ K R M₀ a k j) :=
  wave_side K R 1 (fun i j => by rw [even i j]) a j

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem window_cont (K R : ℝ) (M₀ : ι → ι → ℂ) : Continuous (window K R M₀) := by
  have := hold_cont M₀
  have := (cut_cont R).comp (far_cont (ι := ι))
  unfold window
  exact (by fun_prop : Continuous fun x => Real.exp (-(K * hold M₀ x))).mul (this.pow 2)

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem window_nonneg (K R : ℝ) (M₀ : ι → ι → ℂ) (x : ι → ℝ) : 0 ≤ window K R M₀ x := by unfold window; positivity

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem window_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) {x : ι → ℝ} (h : R ^ 2 ≤ far x) : window K R M₀ x = 0 := by
  rw [window, (cut_far R0 h).1, zero_pow two_ne_zero, mul_zero]

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem glass_size (K R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (q : ι → ℝ) : ‖glass K R M₀ a k q‖ ^ 2 = window K R M₀ (q - a) := by
  have := lens_size K R M₀ a k [] q
  rwa [lens_nil, share, front_nil, one_pow, one_mul] at this

omit [CompleteSpace W] in
/-- What the packet with the momentum `push n` says is, up to a phase, the tone `n` of the state seen through the packet with the momentum `k₀`. -/
theorem begun_tone {K R : ℝ} (K0 : K ≠ 0) (R0 : R ≠ 0) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (a k₀ : ι → ℝ) (n : ι → ℤ) :
    ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ = ‖tone R n fun q => glass K R M₀ a k₀ q • Ψ q‖ := by
  have e : begun K R M₀ Ψ a (push K R k₀ n) [] = Complex.exp ((Real.pi / (2 * R) * ∑ i, n i * a i : ℝ) * Complex.I) • ∫ q, ripple R n q • lens K R M₀ a k₀ [] q • Ψ q := by
    rw [begun_lens, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [lens_push K0 R0, mul_smul, mul_smul]
  rw [e, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [lens_nil]
  rfl

/-- The algebra at one point, for numbers. -/
theorem flow_point {K : ℝ} (K0 : K ≠ 0) (E β z : ℂ) (e C r k ν : ℝ) (hE : (starRingEnd ℂ) E * E = e) :
    k * (e * C ^ 2 * ν) + ((starRingEnd ℂ) (1 * (E * (C : ℂ))) * (-(Complex.I * (K⁻¹ : ℝ)) * ((1 * (E * (-(Complex.I * K * (k + β)) * (C : ℂ) + (r : ℝ)))) * (ν : ℂ) + (1 * (E * (C : ℂ))) * z))).re
      = e * C ^ 2 * (K⁻¹ * z.im - β.re * ν) := by
  have x : (starRingEnd ℂ) (1 * (E * (C : ℂ))) * (-(Complex.I * (K⁻¹ : ℝ)) * ((1 * (E * (-(Complex.I * K * (k + β)) * (C : ℂ) + (r : ℝ)))) * (ν : ℂ) + (1 * (E * (C : ℂ))) * z))
      = (e : ℂ) * C * (-(Complex.I * (K⁻¹ : ℝ)) * ((-(Complex.I * K * (k + β)) * (C : ℂ) + (r : ℝ)) * (ν : ℂ) + (C : ℂ) * z)) := by
    simp only [map_mul, Complex.conj_ofReal, one_mul]
    linear_combination ((C : ℂ) * (-(Complex.I * (K⁻¹ : ℝ)) * ((-(Complex.I * K * (k + β)) * (C : ℂ) + (r : ℝ)) * (ν : ℂ) + (C : ℂ) * z))) * hE
  rw [x]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

omit [CompleteSpace W] in
/-- The algebra at one point, for the packet and the state. -/
theorem glass_point {K : ℝ} (K0 : K ≠ 0) (R : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (j : ι) (q : ι → ℝ) (x y : W) :
    k j * ‖glass K R M₀ a k q • x‖ ^ 2 + (⟪glass K R M₀ a k q • x, (-(Complex.I * (K⁻¹ : ℝ))) • (glass₁ K R M₀ a k j q • x + glass K R M₀ a k q • y)⟫_ℂ).re
      = window K R M₀ (q - a) * (K⁻¹ * (⟪x, y⟫_ℂ).im - (∑ l, (M₀ j l).re * (q - a) l) * ‖x‖ ^ 2) := by
  have nn : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hE : (starRingEnd ℂ) (Complex.exp (-(Complex.I * K * phase 0 k (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a)))) * Complex.exp (-(Complex.I * K * phase 0 k (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a))) = (Real.exp (-(K * hold M₀ (q - a))) : ℝ) := by
    rw [Complex.conj_mul', exp_norm, grip_hold, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have b : (bend (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a) j).re = ∑ l, (M₀ j l).re * (q - a) l := by
    rw [bend, Complex.re_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Complex.re_mul_ofReal, Complex.conj_re]
  have fp := flow_point K0 _ (bend (fun i j => (starRingEnd ℂ) (M₀ i j)) (q - a) j) ⟪x, y⟫_ℂ _ (cut R (far (q - a))) (cut₁ R (far (q - a)) * (2 * (q - a) j)) (k j) (‖x‖ ^ 2) hE
  rw [b] at fp
  rw [norm_smul, mul_pow, glass_size, inner_smul_left, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, nn, window, ← fp, glass, glass₁, wave, wave₁, side]

omit [CompleteSpace W] in
theorem inner_real (r : ℝ) (x : W) : (⟪x, (r : ℂ) • x⟫_ℂ).re = r * ‖x‖ ^ 2 := by
  have nn : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [inner_smul_right, nn, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **All momenta at one place, with the momentum as a factor.** The momentum in the direction `j` times the square of what the packet says, added up over all momenta of the grid, is the whole of `K⁻¹ Im ⟨Ψ, ∂ⱼ Ψ⟩` seen through the square of the packet, and a term with the real part of the width. This is exact, and no equation is used. -/
theorem momentum_sum [DecidableEq ι] {K R : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) {Ψ Ψ' : (ι → ℝ) → W} (cΨ : Continuous Ψ) (cΨ' : Continuous Ψ') (j : ι) (sΨ : Slope (along j) Ψ Ψ') (a k₀ : ι → ℝ) :
    HasSum (fun n : ι → ℤ => push K R k₀ n j * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2)
      ((4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * (K⁻¹ * (⟪Ψ q, Ψ' q⟫_ℂ).im - (∑ l, (M₀ j l).re * (q - a) l) * ‖Ψ q‖ ^ 2)) := by
  have K0 : K ≠ 0 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -(Complex.I * (K⁻¹ : ℝ)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) → W, f = fun q => glass K R M₀ a k₀ q • Ψ q := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : (ι → ℝ) → W, f' = fun q => glass₁ K R M₀ a k₀ j q • Ψ q + glass K R M₀ a k₀ q • Ψ' q := ⟨_, rfl⟩
  have gc := glass_cont K R M₀ a k₀
  have gc₁ := glass₁_cont K R M₀ a k₀ j
  have fc : Continuous f := by rw [hf]; fun_prop
  have fc' : Continuous f' := by rw [hf']; fun_prop
  have zf : ∀ x, (∃ i, R < |x i - a i|) → f x = 0 := fun x hx => by rw [hf]; simp [(glass_out R0 K M₀ a k₀ j hx).1]
  have zf' : ∀ x, (∃ i, R < |x i - a i|) → f' x = 0 := fun x hx => by rw [hf']; simp [(glass_out R0 K M₀ a k₀ j hx).1, (glass_out R0 K M₀ a k₀ j hx).2]
  have d : Slope (along j) f f' := fun q => by
    rw [hf, hf']
    refine ((glass_slope K R even a k₀ j q).smul (sΨ q)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    abel
  have t1 := (all_tones R0 fc zf).mul_left (k₀ j)
  change HasSum (fun n : ι → ℤ => k₀ j * ‖tone R n f‖ ^ 2) _ at t1
  have t2 := two_tones R0 fc (fc'.const_smul c) zf (fun x hx => by rw [zf' x hx, smul_zero])
  have term : ∀ n : ι → ℤ, push K R k₀ n j * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2 = k₀ j * ‖tone R n f‖ ^ 2 + (⟪tone R n f, tone R n fun x => c • f' x⟫_ℂ).re := fun n => by
    have e : tone R n (fun x => c • f' x) = ((Real.pi / (2 * R * K) * n j : ℝ) : ℂ) • tone R n f := by
      have : tone R n (fun x => c • f' x) = c • tone R n f' := by
        rw [tone, tone, ← integral_smul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => smul_comm _ _ _)
      have h2 : -(Complex.I * ((K⁻¹ : ℝ) : ℂ)) * (Complex.I * ((Real.pi / (2 * R) : ℝ) : ℂ) * (n j : ℂ)) = ((Real.pi / (2 * R * K) * n j : ℝ) : ℂ) := by
        have : (Real.pi / (2 * R * K) * n j : ℝ) = K⁻¹ * (Real.pi / (2 * R)) * n j := by field_simp
        rw [this]
        push_cast
        linear_combination (-((K : ℂ)⁻¹) * (Real.pi / (2 * R)) * (n j)) * Complex.I_mul_I
      rw [this, tone_slope fc fc' zf zf' j d n, smul_smul, hc, h2]
    rw [begun_tone K0 R0.ne', ← hf, e, inner_real, push]
    ring
  have i₁ : Integrable fun q => k₀ j * ‖f q‖ ^ 2 := box_integrable (δ := R) (a := a) (by fun_prop) fun x hx => by rw [zf x hx, norm_zero, zero_pow two_ne_zero, mul_zero]
  have i₂ : Integrable fun q => (⟪f q, c • f' q⟫_ℂ).re := box_integrable (δ := R) (a := a) (Complex.continuous_re.comp (fc.inner (fc'.const_smul c))) fun x hx => by rw [zf x hx, inner_zero_left, Complex.zero_re]
  have v : ∫ q, window K R M₀ (q - a) * (K⁻¹ * (⟪Ψ q, Ψ' q⟫_ℂ).im - (∑ l, (M₀ j l).re * (q - a) l) * ‖Ψ q‖ ^ 2) = k₀ j * (∫ q, ‖f q‖ ^ 2) + ∫ q, (⟪f q, c • f' q⟫_ℂ).re := by
    rw [← integral_const_mul, ← integral_add i₁ i₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [hf, hf', hc]
    exact (glass_point K0 R M₀ a k₀ j q (Ψ q) (Ψ' q)).symm
  rw [show (fun n : ι → ℤ => push K R k₀ n j * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2) = fun n => k₀ j * ‖tone R n f‖ ^ 2 + (⟪tone R n f, tone R n fun x => c • f' x⟫_ℂ).re from funext term, v]
  convert t1.add t2 using 1
  ring
end

/-! ### The flow at one place -/

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The kept flow of the state** in the direction `o`: `∑ G o j K⁻¹ Im ⟨Ψ, ∂ⱼ Ψ⟩ + b o ‖Ψ‖²`, with the metric `G` and the shift `b` of the law. -/
noncomputable def flow (L : Law ι W) (K : ℝ) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (o : ι) (q : ι → ℝ) : ℝ := ∑ j, L.metric q o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift q o * ‖Ψ q‖ ^ 2

/-- The size of the state and of its slopes at one point: `‖Ψ‖² + ∑ ‖K⁻¹ ∂ⱼ Ψ‖²`. -/
noncomputable def size (K : ℝ) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (q : ι → ℝ) : ℝ := ‖Ψ q‖ ^ 2 + ∑ j, (K⁻¹ * ‖Ψ₁ j q‖) ^ 2

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem size_cont (K : ℝ) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} (cΨ : Continuous Ψ) (cΨ₁ : ∀ j, Continuous (Ψ₁ j)) : Continuous (size K Ψ Ψ₁) := by
  unfold size
  fun_prop

omit [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem size_nonneg (K : ℝ) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (q : ι → ℝ) : 0 ≤ size K Ψ Ψ₁ q := by unfold size; positivity

omit [Fintype ι] [CompleteSpace W] in
theorem im_cont (K : ℝ) {Ψ Ψ' : (ι → ℝ) → W} (cΨ : Continuous Ψ) (cΨ' : Continuous Ψ') : Continuous fun q => K⁻¹ * (⟪Ψ q, Ψ' q⟫_ℂ).im :=
  continuous_const.mul (Complex.continuous_im.comp (cΨ.inner cΨ'))

omit [CompleteSpace W] in
theorem flow_cont (L : Law ι W) (K : ℝ) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} (cΨ : Continuous Ψ) (cΨ₁ : ∀ j, Continuous (Ψ₁ j)) (o : ι) (cG : ∀ j, Continuous fun q => L.metric q o j) (cb : Continuous fun q => L.shift q o) : Continuous (flow L K Ψ Ψ₁ o) := by
  have := fun j => im_cont K cΨ (cΨ₁ j)
  unfold flow
  fun_prop

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- What is continuous can be integrated against the square of the packet. -/
theorem win_int {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) (a : ι → ℝ) {X : (ι → ℝ) → ℝ} (cX : Continuous X) : Integrable fun q => window K R M₀ (q - a) * X q := by
  refine box_integrable (δ := R) (a := a) (((window_cont K R M₀).comp (by fun_prop)).mul cX) fun q hq => ?_
  rw [window_out R0 K M₀ (x := q - a) (box_far R0 hq), zero_mul]

/-- **The flow of the histories at one place, with the metric and the shift of this place.** The rate of crossing times the square of what the packet says, added up over all momenta of the grid, is the flow of the state seen through the square of the packet. This is exact. -/
theorem flow_frozen [DecidableEq ι] (L : Law ι W) {K R : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) (re0 : ∀ i j, (M₀ i j).re = 0) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W}
    (cΨ : Continuous Ψ) (cΨ₁ : ∀ j, Continuous (Ψ₁ j)) (sΨ : ∀ j, Slope (along j) Ψ (Ψ₁ j)) (a k₀ : ι → ℝ) (o : ι) :
    HasSum (fun n : ι → ℤ => speed L (push K R k₀ n) a o * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2)
      ((4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * (∑ j, L.metric a o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift a o * ‖Ψ q‖ ^ 2)) := by
  have m : ∀ j, HasSum (fun n : ι → ℤ => L.metric a o j * (push K R k₀ n j * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2)) (L.metric a o j * ((4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im))) := fun j => by
    simpa only [re0, zero_mul, Finset.sum_const_zero, sub_zero] using (momentum_sum K1 R0 even cΨ (cΨ₁ j) j (sΨ j) a k₀).mul_left (L.metric a o j)
  have w : HasSum (fun n : ι → ℤ => L.shift a o * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2) (L.shift a o * ((4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * ‖Ψ q‖ ^ 2)) := by
    simpa only [front_nil, one_pow, one_mul, window] using (all_momenta K1 R0 M₀ cΨ a k₀ []).mul_left (L.shift a o)
  have s := (hasSum_sum fun j (_ : j ∈ Finset.univ) => m j).add w
  have hfun : (fun n : ι → ℤ => speed L (push K R k₀ n) a o * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2) = fun n => ∑ j, L.metric a o j * (push K R k₀ n j * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2) + L.shift a o * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2 := funext fun n => by
    rw [speed, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : ∀ q, window K R M₀ (q - a) * (∑ j, L.metric a o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift a o * ‖Ψ q‖ ^ 2) = ∑ j, L.metric a o j * (window K R M₀ (q - a) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im)) + L.shift a o * (window K R M₀ (q - a) * ‖Ψ q‖ ^ 2) := fun q => by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  have hval : (4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * (∑ j, L.metric a o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift a o * ‖Ψ q‖ ^ 2)
      = ∑ j, L.metric a o j * ((4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im)) + L.shift a o * ((4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * ‖Ψ q‖ ^ 2) := by
    simp only [e1]
    rw [integral_add (integrable_finset_sum _ fun j _ => (win_int R0 K M₀ a (im_cont K cΨ (cΨ₁ j))).const_mul _) ((win_int R0 K M₀ a (by fun_prop)).const_mul _), integral_finset_sum _ fun j _ => (win_int R0 K M₀ a (im_cont K cΨ (cΨ₁ j))).const_mul _]
    simp only [integral_const_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
  rw [hfun, hval]
  exact s

omit [CompleteSpace W] in
/-- The difference between the flow with the metric and the shift of the place `a` and the flow with those of the point `q`, at one point near `a`. -/
theorem flow_near (L : Law ι W) {K : ℝ} (K1 : 1 ≤ K) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (a q : ι → ℝ) (o : ι) {Λ : ℝ} (Λ0 : 0 ≤ Λ)
    (lG : ∀ j, |L.metric q o j - L.metric a o j| ≤ Λ * √(far (q - a))) (lb : |L.shift q o - L.shift a o| ≤ Λ * √(far (q - a))) :
    |(∑ j, L.metric a o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift a o * ‖Ψ q‖ ^ 2) - flow L K Ψ Ψ₁ o q| ≤ Λ * (Fintype.card ι + 1) / √K * ((1 + K * far (q - a)) * size K Ψ Ψ₁ q) := by
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have f0 := far_nonneg (q - a)
  obtain ⟨s, hs⟩ : ∃ s, s = √(far (q - a)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  rw [← hs] at lG lb
  have root : s ≤ (1 + K * far (q - a)) / √K := by
    have hu : (s * √K) ^ 2 = K * far (q - a) := by rw [hs, mul_pow, Real.sq_sqrt f0, Real.sq_sqrt K0.le]; ring
    rw [le_div_iff₀ rK]
    nlinarith [sq_nonneg (s * √K - 1)]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ‖Ψ q‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ι → ℝ, y = fun j => K⁻¹ * ‖Ψ₁ j q‖ := ⟨_, rfl⟩
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have y0 : ∀ j, 0 ≤ y j := fun j => by rw [hy]; positivity
  have Y0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have each : ∀ j, |K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im| ≤ 1 / 2 * (ν + y j ^ 2) := fun j => by
    have i1 : |(⟪Ψ q, Ψ₁ j q⟫_ℂ).im| ≤ ‖Ψ q‖ * ‖Ψ₁ j q‖ := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    have k0 : 0 ≤ K⁻¹ := by positivity
    rw [abs_mul, abs_of_nonneg k0]
    have : K⁻¹ * |(⟪Ψ q, Ψ₁ j q⟫_ℂ).im| ≤ ‖Ψ q‖ * y j := by
      rw [hy]
      calc _ ≤ K⁻¹ * (‖Ψ q‖ * ‖Ψ₁ j q‖) := mul_le_mul_of_nonneg_left i1 k0
        _ = _ := by ring
    rw [hν]
    nlinarith [sq_nonneg (‖Ψ q‖ - y j)]
  have sum : ∑ j, 1 / 2 * (ν + y j ^ 2) = Fintype.card ι / 2 * ν + 1 / 2 * ∑ j, y j ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have diff : (∑ j, L.metric a o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift a o * ‖Ψ q‖ ^ 2) - flow L K Ψ Ψ₁ o q = ∑ j, (L.metric a o j - L.metric q o j) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + (L.shift a o - L.shift q o) * ν := by
    rw [flow, hν, add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have N0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have small : |∑ j, (L.metric a o j - L.metric q o j) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + (L.shift a o - L.shift q o) * ν| ≤ Λ * s * ((Fintype.card ι + 1) * (ν + ∑ j, y j ^ 2)) := by
    have one : ∀ j, |(L.metric a o j - L.metric q o j) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im)| ≤ Λ * s * (1 / 2 * (ν + y j ^ 2)) := fun j => by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (lG j) (each j) (abs_nonneg _) (by positivity)
    have two : |(L.shift a o - L.shift q o) * ν| ≤ Λ * s * ν := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg ν0]
      exact mul_le_mul_of_nonneg_right lb ν0
    calc _ ≤ |∑ j, (L.metric a o j - L.metric q o j) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im)| + |(L.shift a o - L.shift q o) * ν| := abs_add_le _ _
      _ ≤ ∑ j, Λ * s * (1 / 2 * (ν + y j ^ 2)) + Λ * s * ν := add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => one j)) two
      _ = Λ * s * (Fintype.card ι / 2 * ν + 1 / 2 * ∑ j, y j ^ 2 + ν) := by rw [← Finset.mul_sum, sum]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg N0 ν0, mul_nonneg N0 Y0]
  have sz : size K Ψ Ψ₁ q = ν + ∑ j, y j ^ 2 := by rw [size, hν, hy]
  rw [diff, sz]
  have S0 : 0 ≤ (Fintype.card ι + 1) * (ν + ∑ j, y j ^ 2) := by positivity
  calc _ ≤ Λ * s * ((Fintype.card ι + 1) * (ν + ∑ j, y j ^ 2)) := small
    _ ≤ Λ * ((1 + K * far (q - a)) / √K) * ((Fintype.card ι + 1) * (ν + ∑ j, y j ^ 2)) := by gcongr
    _ = _ := by ring

/-- **The flow of the state is the flow of the histories, at one place.** Take any state with continuous slopes, and a width without a real part. At one place `a`, the rate of crossing times the square of what the packet says, added up over all momenta of the grid, is the flow of the state seen through the square of the packet. The error comes only from the change of the metric and of the shift over the packet, and it is at most a number over `√K`. No equation is used. -/
theorem flow_is [DecidableEq ι] (L : Law ι W) {K R : ℝ} (K1 : 1 ≤ K) (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) (re0 : ∀ i j, (M₀ i j).re = 0) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W}
    (cΨ : Continuous Ψ) (cΨ₁ : ∀ j, Continuous (Ψ₁ j)) (sΨ : ∀ j, Slope (along j) Ψ (Ψ₁ j)) (a k₀ : ι → ℝ) (o : ι) (cG : ∀ j, Continuous fun q => L.metric q o j) (cb : Continuous fun q => L.shift q o) {Λ : ℝ} (Λ0 : 0 ≤ Λ)
    (lip : ∀ q, far (q - a) ≤ R ^ 2 → (∀ j, |L.metric q o j - L.metric a o j| ≤ Λ * √(far (q - a))) ∧ |L.shift q o - L.shift a o| ≤ Λ * √(far (q - a))) :
    Summable (fun n : ι → ℤ => speed L (push K R k₀ n) a o * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2) ∧
      |∑' n : ι → ℤ, speed L (push K R k₀ n) a o * ‖begun K R M₀ Ψ a (push K R k₀ n) []‖ ^ 2 - (4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - a) * flow L K Ψ Ψ₁ o q|
        ≤ (4 * R) ^ Fintype.card ι * (Λ * (Fintype.card ι + 1) / √K) * ∫ q, window K R M₀ (q - a) * ((1 + K * far (q - a)) * size K Ψ Ψ₁ q) := by
  have h := flow_frozen L K1 R0 even re0 cΨ cΨ₁ sΨ a k₀ o
  refine ⟨h.summable, ?_⟩
  have cf : Continuous fun q : ι → ℝ => far (q - a) := far_cont.comp (by fun_prop)
  have cs := size_cont K cΨ cΨ₁
  have ci := fun j => im_cont K cΨ (cΨ₁ j)
  have iA := win_int R0 K M₀ a (by fun_prop : Continuous fun q => ∑ j, L.metric a o j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.shift a o * ‖Ψ q‖ ^ 2)
  have iB := win_int R0 K M₀ a (flow_cont L K cΨ cΨ₁ o cG cb)
  have iD := win_int R0 K M₀ a (by fun_prop : Continuous fun q => (1 + K * far (q - a)) * size K Ψ Ψ₁ q)
  rw [h.tsum_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_sub iA iB, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (iA.sub iB).abs (iD.const_mul _) fun q => ?_)
  beta_reduce
  have w0 := window_nonneg K R M₀ (q - a)
  rw [← mul_sub, abs_mul, abs_of_nonneg w0, mul_left_comm]
  rcases le_or_gt (far (q - a)) (R ^ 2) with near | out
  · obtain ⟨lG, lb⟩ := lip q near
    exact mul_le_mul_of_nonneg_left (flow_near L K1 Ψ Ψ₁ a q o Λ0 lG lb) w0
  · rw [window_out R0 K M₀ out.le, zero_mul, zero_mul]
end

/-! ### The flow through the surface -/

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- **The squares of the packets at all places on the surface**, each with its squared distance in widths, add up to at most a fixed number times the bell across the surface. -/
theorem window_places {M₀ : ι → ι → ℂ} {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (R : ℝ) (o : ι) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (q a₀ : ι → ℝ) (F : Finset (ι → ℤ)), (∀ m ∈ F, m o = 0) →
      ∑ m ∈ F, window K R M₀ (q - spot K a₀ m) * (1 + K * far (q - spot K a₀ m)) ≤ C * bell (μ / 4) K (a₀ o) o q := by
  obtain ⟨C₀, C₀0, h₀⟩ := surface_places μ0 low o 0
  obtain ⟨C₁, C₁0, h₁⟩ := surface_places μ0 low o 1
  refine ⟨C₀ + Fintype.card ι * C₁, by positivity, fun K K1 q a₀ F flat => ?_⟩
  have K0 : 0 ≤ K := by linarith
  have each : ∀ m, window K R M₀ (q - spot K a₀ m) * (1 + K * far (q - spot K a₀ m)) ≤ front K [] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) + ∑ i, front K [i] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) := fun m => by
    have c1 : cut R (far (q - spot K a₀ m)) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (cut_le R _).1
    have e : ∑ i, front K [i] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) = K * far (q - spot K a₀ m) * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) := by
      rw [← Finset.sum_mul, far, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [front_cons, front_nil, mul_one, mul_pow, Real.sq_sqrt K0]
    have f0 := far_nonneg (q - spot K a₀ m)
    rw [e, front_nil, one_pow, one_mul, window]
    calc _ = Real.exp (-(K * hold M₀ (q - spot K a₀ m))) * (1 + K * far (q - spot K a₀ m)) * cut R (far (q - spot K a₀ m)) ^ 2 := by ring
      _ ≤ Real.exp (-(K * hold M₀ (q - spot K a₀ m))) * (1 + K * far (q - spot K a₀ m)) := mul_le_of_le_one_right (by positivity) c1
      _ = _ := by ring
  calc _ ≤ ∑ m ∈ F, (front K [] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) + ∑ i, front K [i] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m)))) := Finset.sum_le_sum fun m _ => each m
    _ = ∑ m ∈ F, front K [] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) + ∑ i, ∑ m ∈ F, front K [i] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) := by rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ C₀ * bell (μ / 4) K (a₀ o) o q + ∑ _i : ι, C₁ * bell (μ / 4) K (a₀ o) o q := add_le_add (h₀ K K1 q a₀ F flat [] rfl) (Finset.sum_le_sum fun i _ => h₁ K K1 q a₀ F flat [i] rfl)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The flow of the state through the surface is the flow of the histories.** Take the places of the grid on the surface `q o = a₀ o` and all momenta of the grid. The rate of crossing times the square of what the packet says, added up over all these starts, is the flow of the state in the direction `o`, weighed with the squares of the packets on the surface. The error is at most a number over `√K` times the size of the state and of its slopes in a layer of the thickness `1 / √K` at the surface. The state needs continuous slopes and no equation. `Λ` bounds how fast the metric and the shift change near the places. -/
theorem flow_through [DecidableEq ι] (L : Law ι W) {R : ℝ} (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) (re0 : ∀ i j, (M₀ i j).re = 0) {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (o : ι)
    (cG : ∀ j, Continuous fun q => L.metric q o j) (cb : Continuous fun q => L.shift q o) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), Continuous Ψ → (∀ j, Continuous (Ψ₁ j)) → (∀ j, Slope (along j) Ψ (Ψ₁ j)) → ∀ (a₀ k₀ : ι → ℝ) (F : Finset (ι → ℤ)), (∀ m ∈ F, m o = 0) → ∀ Λ, 0 ≤ Λ →
      (∀ m ∈ F, ∀ q, far (q - spot K a₀ m) ≤ R ^ 2 → (∀ j, |L.metric q o j - L.metric (spot K a₀ m) o j| ≤ Λ * √(far (q - spot K a₀ m))) ∧ |L.shift q o - L.shift (spot K a₀ m) o| ≤ Λ * √(far (q - spot K a₀ m))) →
      ∀ B, MeasurableSet B → IntegrableOn (size K Ψ Ψ₁) B → (∀ m ∈ F, {q | far (q - spot K a₀ m) ≤ R ^ 2} ⊆ B) →
        (∀ m ∈ F, Summable fun n : ι → ℤ => speed L (push K R k₀ n) (spot K a₀ m) o * ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2) ∧
        |∑ m ∈ F, ∑' n : ι → ℤ, speed L (push K R k₀ n) (spot K a₀ m) o * ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2 - (4 * R) ^ Fintype.card ι * ∫ q, (∑ m ∈ F, window K R M₀ (q - spot K a₀ m)) * flow L K Ψ Ψ₁ o q|
          ≤ C * Λ / √K * ∫ q in B, bell (μ / 4) K (a₀ o) o q * size K Ψ Ψ₁ q := by
  obtain ⟨C, C0, hC⟩ := window_places μ0 low R o
  refine ⟨(4 * R) ^ Fintype.card ι * (Fintype.card ι + 1) * C, by positivity, fun K K1 Ψ Ψ₁ cΨ cΨ₁ sΨ a₀ k₀ F flat Λ Λ0 lip B mB iB inside => ?_⟩
  have one := fun m (hm : m ∈ F) => flow_is L K1 R0 even re0 cΨ cΨ₁ sΨ (spot K a₀ m) k₀ o cG cb Λ0 (lip m hm)
  refine ⟨fun m hm => (one m hm).1, ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have cs := size_cont K cΨ cΨ₁
  have iflow := fun m => win_int R0 K M₀ (spot K a₀ m) (flow_cont L K cΨ cΨ₁ o cG cb)
  have cD : ∀ m, Continuous fun q => (1 + K * far (q - spot K a₀ m)) * size K Ψ Ψ₁ q := fun m => by
    have : Continuous fun q : ι → ℝ => far (q - spot K a₀ m) := far_cont.comp (by fun_prop)
    fun_prop
  have iD := fun m => win_int R0 K M₀ (spot K a₀ m) (cD m)
  have split : ∫ q, (∑ m ∈ F, window K R M₀ (q - spot K a₀ m)) * flow L K Ψ Ψ₁ o q = ∑ m ∈ F, ∫ q, window K R M₀ (q - spot K a₀ m) * flow L K Ψ Ψ₁ o q := by
    simp only [Finset.sum_mul]
    exact integral_finset_sum _ fun m _ => iflow m
  have iL := bell_int (by positivity : 0 ≤ μ / 4) K0.le (a₀ o) o cs (size_nonneg K Ψ Ψ₁) iB
  have inB : ∀ m ∈ F, ∫ q, window K R M₀ (q - spot K a₀ m) * ((1 + K * far (q - spot K a₀ m)) * size K Ψ Ψ₁ q) = ∫ q in B, window K R M₀ (q - spot K a₀ m) * ((1 + K * far (q - spot K a₀ m)) * size K Ψ Ψ₁ q) := fun m hm =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [window_out R0 K M₀ (le_of_not_ge fun h => hq (inside m hm h)), zero_mul]).symm
  rw [split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ m ∈ F, |∑' n : ι → ℤ, speed L (push K R k₀ n) (spot K a₀ m) o * ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2 - (4 * R) ^ Fintype.card ι * ∫ q, window K R M₀ (q - spot K a₀ m) * flow L K Ψ Ψ₁ o q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ F, (4 * R) ^ Fintype.card ι * (Λ * (Fintype.card ι + 1) / √K) * ∫ q in B, window K R M₀ (q - spot K a₀ m) * ((1 + K * far (q - spot K a₀ m)) * size K Ψ Ψ₁ q) := Finset.sum_le_sum fun m hm => by
        rw [← inB m hm]
        exact (one m hm).2
    _ = (4 * R) ^ Fintype.card ι * (Λ * (Fintype.card ι + 1) / √K) * ∫ q in B, ∑ m ∈ F, window K R M₀ (q - spot K a₀ m) * ((1 + K * far (q - spot K a₀ m)) * size K Ψ Ψ₁ q) := by
        rw [← Finset.mul_sum, integral_finset_sum _ fun m _ => (iD m).integrableOn]
    _ ≤ (4 * R) ^ Fintype.card ι * (Λ * (Fintype.card ι + 1) / √K) * ∫ q in B, C * (bell (μ / 4) K (a₀ o) o q * size K Ψ Ψ₁ q) := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finset_sum _ fun m _ => (iD m).integrableOn) (iL.const_mul _) fun q => ?_) (by positivity)
        beta_reduce
        simp only [← mul_assoc]
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hC K K1 q a₀ F flat) (size_nonneg K Ψ Ψ₁ q)
    _ = _ := by rw [integral_const_mul]; ring

omit [CompleteSpace W] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- A function with a continuous slope changes at most at a fixed rate near a closed and bounded set. -/
theorem lip_exists {g : (ι → ℝ) → ℝ} (sg : ContDiff ℝ 1 g) {A : Set (ι → ℝ)} (hA : IsCompact A) (R : ℝ) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ a ∈ A, ∀ q, far (q - a) ≤ R ^ 2 → |g q - g a| ≤ Λ * √(far (q - a)) := by
  have k : IsCompact ((fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) '' (A ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)) := (hA.prod (isCompact_closedBall _ _)).image (by fun_prop)
  obtain ⟨D, hD⟩ := k.exists_bound_of_continuousOn (sg.continuous_fderiv le_rfl).continuousOn
  refine ⟨|D|, abs_nonneg D, fun a ha q hq => ?_⟩
  have inball : ∀ x ∈ Metric.closedBall a |R|, ‖fderiv ℝ g x‖ ≤ |D| := fun x hx => (hD x ⟨(a, x - a), ⟨ha, by rwa [mem_closedBall_zero_iff, ← dist_eq_norm, ← Metric.mem_closedBall]⟩, by simp⟩).trans (le_abs_self D)
  have qa : ‖q - a‖ ≤ √(far (q - a)) := norm_le_far _
  have qin : q ∈ Metric.closedBall a |R| := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact qa.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hq)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => (sg.differentiable le_rfl).differentiableAt) inball (convex_closedBall a |R|) (Metric.mem_closedBall_self (abs_nonneg R)) qin
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left qa (abs_nonneg D))
end

/-! ### What is kept along a history -/

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The same for a metric and a shift with continuous slopes**, and places in a closed and bounded set `A` on the surface. One number `C` for all states, all `K` and all such places. In words: the weight of the histories that cross the surface forward minus the weight of those that cross backward is the flow of the state through the surface, averaged over a layer of the thickness `1 / √K`. -/
theorem flow_surface [DecidableEq ι] (L : Law ι W) {R : ℝ} (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) (re0 : ∀ i j, (M₀ i j).re = 0) {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (o : ι)
    (sG : ∀ j, ContDiff ℝ 1 fun q => L.metric q o j) (sb : ContDiff ℝ 1 fun q => L.shift q o) {A : Set (ι → ℝ)} (hA : IsCompact A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), Continuous Ψ → (∀ j, Continuous (Ψ₁ j)) → (∀ j, Slope (along j) Ψ (Ψ₁ j)) → ∀ (a₀ k₀ : ι → ℝ) (F : Finset (ι → ℤ)), (∀ m ∈ F, m o = 0) → (∀ m ∈ F, spot K a₀ m ∈ A) →
      ∀ B, MeasurableSet B → IntegrableOn (size K Ψ Ψ₁) B → (∀ m ∈ F, {q | far (q - spot K a₀ m) ≤ R ^ 2} ⊆ B) →
        (∀ m ∈ F, Summable fun n : ι → ℤ => speed L (push K R k₀ n) (spot K a₀ m) o * ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2) ∧
        |∑ m ∈ F, ∑' n : ι → ℤ, speed L (push K R k₀ n) (spot K a₀ m) o * ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2 - (4 * R) ^ Fintype.card ι * ∫ q, (∑ m ∈ F, window K R M₀ (q - spot K a₀ m)) * flow L K Ψ Ψ₁ o q|
          ≤ C / √K * ∫ q in B, bell (μ / 4) K (a₀ o) o q * size K Ψ Ψ₁ q := by
  choose ΛG ΛG0 hG using fun j => lip_exists (sG j) hA R
  obtain ⟨Λb, Λb0, hb⟩ := lip_exists sb hA R
  obtain ⟨C, C0, h⟩ := flow_through L R0 even re0 μ0 low o (fun j => (sG j).continuous) sb.continuous
  have Λ0 : 0 ≤ ∑ j, ΛG j + Λb := add_nonneg (Finset.sum_nonneg fun j _ => ΛG0 j) Λb0
  refine ⟨C * (∑ j, ΛG j + Λb), by positivity, fun K K1 Ψ Ψ₁ cΨ cΨ₁ sΨ a₀ k₀ F flat inA B mB iB inside => ?_⟩
  exact h K K1 Ψ Ψ₁ cΨ cΨ₁ sΨ a₀ k₀ F flat _ Λ0 (fun m hm q hq => ⟨fun j => (hG j _ (inA m hm) q hq).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => ΛG0 j) (Finset.mem_univ j)).trans (by linarith)) (Real.sqrt_nonneg _)),
    (hb _ (inA m hm) q hq).trans (mul_le_mul_of_nonneg_right (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ΛG0 j]) (Real.sqrt_nonneg _))⟩) B mB iB inside

omit [CompleteSpace W] in
/-- **Schrödinger's equation with a self-adjoint energy keeps the size.** -/
theorem norm_kept {T : ℝ} {H : ℝ → W →L[ℂ] W} (self : ∀ s ∈ Icc 0 T, ∀ x y, ⟪H s x, y⟫_ℂ = ⟪x, H s y⟫_ℂ) {φ : ℝ → W} (cφ : ContinuousOn φ (Icc 0 T)) (dφ : ∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖φ t‖ = ‖φ 0‖ := by
  have T0 : 0 ≤ T := ht.1.trans ht.2
  have c : ContinuousOn (fun s => ‖φ s‖ ^ 2) (Icc 0 T) := cφ.norm.pow 2
  have d : ∀ s ∈ interior (Icc 0 T), HasDerivWithinAt (fun s => ‖φ s‖ ^ 2) 0 (interior (Icc 0 T)) s := fun s hs => by
    rw [interior_Icc] at hs
    have := Anyinside.slope_square (dφ s hs)
    rw [steady (self s (Ioo_subset_Icc_self hs)), mul_zero] at this
    exact this.hasDerivWithinAt
  have up := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) c d (fun _ _ => le_rfl) ⟨le_rfl, T0⟩ ht ht.1
  have down := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) c d (fun _ _ => le_rfl) ⟨le_rfl, T0⟩ ht ht.1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_antisymm down up)
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {L : Law ι W} {n : ℕ} {T R : ℝ} {Z : Set ((ι → ℝ) × (ι → ℝ))} {q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ} {M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ} {c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ} {A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ} {M₀ : ι → ι → ℂ}

/-- **The weight of a history is the same at all its moments**, up to `C / √K`, for most starts on the surface. The size of what the state says along the history that starts at `x`, at any moment `t x`, minus its size at the start: the squares of these differences, added up over the starts on the surface, are at most a number over `K` times the weight of the state in the layer, and the whole of the state over `K ^ j`. -/
theorem sizes_kept [CompleteSpace W] {j : ℕ} (many : 3 * Fintype.card ι + 2 * j ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (ch : Changes L n T R Z q p M c A) (cr : Crude T R Z q p M c A W) (F : Flows L T Z q p M c A)
    {μ : ℝ} (μ0 : 0 < μ) (low : ∀ x : ι → ℝ, μ * far x ≤ hold M₀ x) (be : Begins Z M₀ q p M c A)
    {e : ℝ} (e0 : 0 ≤ e) (he : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ‖L.energy (q z s)‖ ≤ e) (self : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x y, ⟪L.energy (q z s) x, y⟫_ℂ = ⟪x, L.energy (q z s) y⟫_ℂ) (o : ι) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → (∀ x ∈ G, x.1 o = 0) → ∀ t : (ι → ℤ) × (ι → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
        ∑ x ∈ G, (‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x)‖ - ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖) ^ 2 ≤ C / K * (layer (μ / 4) K (a₀ o) o B Ψ + (∫ q in B, ‖Ψ q‖ ^ 2) / K ^ j) := by
  obtain ⟨C, C0, h⟩ := sum_crossings many T0 R0 ch cr F μ0 low be e0 he self o
  refine ⟨C, C0, fun K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat t ht => ?_⟩
  refine (Finset.sum_le_sum fun x hx => ?_).trans (h K K1 Ψ cΨ B mB iB inside φ hφ a₀ k₀ G hG flat t ht)
  obtain ⟨f₁, f₂, f₃⟩ := hφ _ (hG x hx)
  have k := norm_kept (H := fun s => L.energy (q (start K R a₀ k₀ x) s)) (self _ (hG x hx)) f₁ f₂ (ht x hx)
  rw [f₃] at k
  rw [← k, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
end

/-! ### The flow is kept -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The slope of the flow in the direction `i` along this direction, at one point. `G'` and `b'` are the slopes of the metric and of the shift there. -/
theorem flow_slope (L : Law ι W) (K : ℝ) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} {Ψ₂ : ι → ι → (ι → ℝ) → W} (q : ι → ℝ) (i : ι) {G' : ι → ℝ} {b' : ℝ}
    (dΨ : HasDerivAt (fun t : ℝ => Ψ (q + t • along i)) (Ψ₁ i q) 0) (dΨ₁ : ∀ j, HasDerivAt (fun t : ℝ => Ψ₁ j (q + t • along i)) (Ψ₂ j i q) 0)
    (dG : ∀ j, HasDerivAt (fun t : ℝ => L.metric (q + t • along i) i j) (G' j) 0) (db : HasDerivAt (fun t : ℝ => L.shift (q + t • along i) i) b' 0) :
    HasDerivAt (fun t : ℝ => flow L K Ψ Ψ₁ i (q + t • along i))
      (∑ j, (G' j * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + L.metric q i j * (K⁻¹ * ((⟪Ψ q, Ψ₂ j i q⟫_ℂ).im + (⟪Ψ₁ i q, Ψ₁ j q⟫_ℂ).im))) + (b' * ‖Ψ q‖ ^ 2 + L.shift q i * (2 * (⟪Ψ q, Ψ₁ i q⟫_ℂ).re))) 0 := by
  have inn : ∀ j, HasDerivAt (fun t : ℝ => (⟪Ψ (q + t • along i), Ψ₁ j (q + t • along i)⟫_ℂ).im) ((⟪Ψ q, Ψ₂ j i q⟫_ℂ).im + (⟪Ψ₁ i q, Ψ₁ j q⟫_ℂ).im) 0 := fun j => by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (dΨ.inner ℂ (dΨ₁ j))
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero, map_add, Complex.imCLM_apply]
  have nrm : HasDerivAt (fun t : ℝ => ‖Ψ (q + t • along i)‖ ^ 2) (2 * (⟪Ψ q, Ψ₁ i q⟫_ℂ).re) 0 := by
    have := Anyinside.slope_square dΨ
    simpa only [zero_smul, add_zero] using this
  have all := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (dG j).mul ((inn j).const_mul K⁻¹)).add (db.mul nrm)
  refine all.congr_deriv ?_
  simp only [zero_smul, add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem im_flip (x y : W) : (⟪x, y⟫_ℂ).im = -(⟪y, x⟫_ℂ).im := by
  rw [← inner_conj_symm, Complex.conj_im]

omit [DecidableEq ι] in
/-- **The slopes of the flow add up to zero** at a point where the equation holds in the order in which the flow is kept. `x` is the state there, `u i` its slopes and `w i j` its second slopes; `g`, `b`, `V`, `h` are the metric, the shift, the potential and the energy of the content there, and `G' i j`, `b' i` the slopes of `g i j` and `b i` in the direction `i`. -/
theorem kept_point {K : ℝ} (K0 : K ≠ 0) {x : W} {u : ι → W} {w : ι → ι → W} {g G' : ι → ι → ℝ} {b b' : ι → ℝ} {r V : ℝ} {h : W →L[ℂ] W} (even : ∀ i j, g i j = g j i) (self : ∀ y z, ⟪h y, z⟫_ℂ = ⟪y, h z⟫_ℂ)
    (eq : (K : ℂ)⁻¹ ^ 2 • ∑ i, ∑ j, (g i j : ℂ) • w i j + (2 * Complex.I * (K : ℂ)⁻¹) • ∑ i, (b i : ℂ) • u i + (K : ℂ)⁻¹ ^ 2 • ∑ j, ((∑ i, G' i j : ℝ) : ℂ) • u j + ((K : ℂ)⁻¹ ^ 2 * (r : ℂ) + Complex.I * (K : ℂ)⁻¹ * ((∑ i, b' i : ℝ) : ℂ)) • x
      = (V : ℂ) • x + (2 * (K : ℂ)⁻¹) • h x) :
    ∑ i, (∑ j, (G' i j * (K⁻¹ * (⟪x, u j⟫_ℂ).im) + g i j * (K⁻¹ * ((⟪x, w j i⟫_ℂ).im + (⟪u i, u j⟫_ℂ).im))) + (b' i * ‖x‖ ^ 2 + b i * (2 * (⟪x, u i⟫_ℂ).re))) = 0 := by
  have nn : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hx : (⟪x, h x⟫_ℂ).im = 0 := by
    have a := self x x
    rw [← inner_conj_symm] at a
    have c := congrArg Complex.im a
    rw [Complex.conj_im] at c
    linarith
  have k2 : (K : ℂ)⁻¹ ^ 2 = ((K⁻¹ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have k1 : (K : ℂ)⁻¹ = ((K⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e := congrArg (fun y => (⟪x, y⟫_ℂ).im) eq
  simp only [inner_add_right, inner_smul_right, inner_sum, nn] at e
  rw [k2, k1] at e
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.im_sum, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, hx, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one, one_mul] at e
  obtain ⟨S1, h1⟩ : ∃ S1, S1 = ∑ i, ∑ j, g i j * (⟪x, w i j⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨S2, h2⟩ : ∃ S2, S2 = ∑ i, b i * (⟪x, u i⟫_ℂ).re := ⟨_, rfl⟩
  obtain ⟨S3, h3⟩ : ∃ S3, S3 = ∑ j, (∑ i, G' i j) * (⟪x, u j⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨S4, h4⟩ : ∃ S4, S4 = ∑ i, b' i := ⟨_, rfl⟩
  rw [← h1, ← h2, ← h3, ← h4] at e
  have p1 : ∑ i, ∑ j, G' i j * (K⁻¹ * (⟪x, u j⟫_ℂ).im) = K⁻¹ * S3 := by
    rw [h3, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have p2 : ∑ i, ∑ j, g i j * (K⁻¹ * (⟪x, w j i⟫_ℂ).im) = K⁻¹ * S1 := by
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [even i j]; ring
  have p3 : ∑ i, ∑ j, g i j * (K⁻¹ * (⟪u i, u j⟫_ℂ).im) = 0 := by
    have flip : ∑ i, ∑ j, g i j * (K⁻¹ * (⟪u i, u j⟫_ℂ).im) = -∑ i, ∑ j, g i j * (K⁻¹ * (⟪u i, u j⟫_ℂ).im) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [even j i, im_flip (u j) (u i)]; ring
    linarith
  have p4 : ∑ i, b i * (2 * (⟪x, u i⟫_ℂ).re) = 2 * S2 := by
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e' : K⁻¹ * S3 + K⁻¹ * S1 + S4 * ‖x‖ ^ 2 + 2 * S2 = K * (K⁻¹ ^ 2 * S1 + 2 * K⁻¹ * S2 + K⁻¹ ^ 2 * S3 + K⁻¹ * S4 * ‖x‖ ^ 2) := by field_simp; ring
  rw [e, mul_zero] at e'
  simp only [mul_add, Finset.sum_add_distrib]
  rw [p1, p2, p3, p4, ← Finset.sum_mul, ← h4]
  linarith

/-- The slope of a real coefficient with a continuous slope along an axis. -/
theorem real_slope {U : Set (ι → ℝ)} (Uo : IsOpen U) {c : (ι → ℝ) → ℝ} (sc : ContDiffOn ℝ 1 c U) (i : ι) {q : ι → ℝ} (hq : q ∈ U) : HasDerivAt (fun t : ℝ => c (q + t • along i)) (fderiv ℝ c q (along i)) 0 := by
  have d : HasFDerivAt c (fderiv ℝ c q) (q + (0 : ℝ) • along i) := by
    rw [zero_smul, add_zero]
    exact ((sc.contDiffAt (Uo.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => q + t • along i) (along i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along i)).const_add q
  exact d.comp_hasDerivAt 0 l

/-- **The flow is kept.** Let the state solve the usual equation on the open set `U`, with real coefficients in the order `∂ᵢ (G ∂ⱼ)` for the metric and `b ∂ + ∂ b` for the shift, and with a self-adjoint energy of the content. Then the flow in each direction has a slope along this direction, and these slopes add up to zero at every point of `U`. -/
theorem flow_kept {U : Set (ι → ℝ)} (Uo : IsOpen U) {K : ℝ} (K0 : K ≠ 0) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fit : Fit U G b a r d V h)
    (order : ∀ q ∈ U, ∀ j, a q j = ∑ i, fderiv ℝ (fun p => G p i j) q (along i)) (order' : ∀ q ∈ U, d q = ∑ i, fderiv ℝ (fun p => b p i) q (along i)) (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ)
    {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} {Ψ₂ : ι → ι → (ι → ℝ) → W} (so : Solves U K G b a r d V h Ψ Ψ₁ Ψ₂) :
    ∃ D : ι → (ι → ℝ) → ℝ, (∀ i, SlopeOn U (along i) (flow (weak G b a r d V h) K Ψ Ψ₁ i) (D i)) ∧ ∀ q ∈ U, ∑ i, D i q = 0 := by
  refine ⟨fun i q => ∑ j, (fderiv ℝ (fun p => G p i j) q (along i) * (K⁻¹ * (⟪Ψ q, Ψ₁ j q⟫_ℂ).im) + G q i j * (K⁻¹ * ((⟪Ψ q, Ψ₂ j i q⟫_ℂ).im + (⟪Ψ₁ i q, Ψ₁ j q⟫_ℂ).im))) + (fderiv ℝ (fun p => b p i) q (along i) * ‖Ψ q‖ ^ 2 + b q i * (2 * (⟪Ψ q, Ψ₁ i q⟫_ℂ).re)),
    fun i q hq => ?_, fun q hq => ?_⟩
  · exact flow_slope (weak G b a r d V h) K q i (so.slope i q hq) (fun j => so.slope₁ j i q hq) (fun j => real_slope Uo ((fit.metric i j).of_le (by norm_num)) i hq) (real_slope Uo (fit.shift i) i hq)
  · refine kept_point K0 (r := r q) (V := V q) (h := h q) (fit.even q hq) (self q hq) ?_
    have := so.equation q hq
    simp only [order q hq, order' q hq] at this
    exact this
end

#print axioms bell_cont
#print axioms bell_pos
#print axioms bell_le
#print axioms bell_int
#print axioms surface_places
#print axioms surface_starts
#print axioms add_layer
#print axioms layer_nonneg
#print axioms sum_crossings
#print axioms flow_errors
#print axioms few_bad_crossings
#print axioms bad_share
#print axioms speed_le
#print axioms tone_int
#print axioms two_tones
#print axioms ripple_slope
#print axioms tone_slope
#print axioms lens_nil
#print axioms glass_cont
#print axioms glass₁_cont
#print axioms glass_out
#print axioms glass_slope
#print axioms window_cont
#print axioms window_nonneg
#print axioms window_out
#print axioms glass_size
#print axioms begun_tone
#print axioms flow_point
#print axioms glass_point
#print axioms inner_real
#print axioms momentum_sum
#print axioms size_cont
#print axioms size_nonneg
#print axioms im_cont
#print axioms flow_cont
#print axioms win_int
#print axioms flow_frozen
#print axioms flow_near
#print axioms flow_is
#print axioms window_places
#print axioms flow_through
#print axioms lip_exists
#print axioms flow_surface
#print axioms norm_kept
#print axioms sizes_kept
#print axioms flow_slope
#print axioms im_flip
#print axioms kept_point
#print axioms real_slope
#print axioms flow_kept
end Crossings
