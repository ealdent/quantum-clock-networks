import Longenough
import Clockinside

/- **One least time for every clock inside the universe.**

`Clockinside.one_time` puts a rest with the states `Y` and a clock with `m` levels and the frequency `ω` inside a universe like ours with one size. The good histories last at least a time `t₀ > 0`, and one step of the clock is `2π / (m ω)`. But there `t₀` was chosen after the clock. So it was not excluded that `t₀` gets smaller when the clock gets finer, and it was not shown that a clock makes even one step within a good history.

**What is proved.** `every_clock`: for a given start of the rest at one size, the room `R`, the part `c₀` and, for each `δ` and `ε`, the time `t₀ > 0` are chosen before the clock. With these, all of `Clockinside.one_time` holds for EVERY number `m` of levels, every frequency `ω` and every energy `g` of the rest. For every number `s` of steps, each clock with `m ω` at least some `B` makes `s` steps within `t₀`, so within every good history (`many_steps`). Three things are used. The two numbers about packets that are right for `Y` are right for the rest with a clock of any number of levels, because the squares are sums over the levels (`missed_both`, `fast_both`). The condition at the one size holds with the same numbers for every clock, because the numbers are made of norms and setting the clock keeps norms (`bounded_with`, `clock_bounded`). And `t₀` is chosen before the other matter (`Longenough.every_state_at_rest`).

**What this does not show.** How large `K` has to be depends on the clock, on `m`, `ω` and `g`: for a finer clock the energies have to be further below the Planck energy. Nothing is shown for one fixed `K` and all clocks together. The packets `q p M c A` are chosen after the clock, though the histories are the same (`Longway.same_histories`). The states `Y` of the rest are fixed before `t₀`, and the energy `g` of the rest does not depend on the size. For other spaces of the other matter than a rest with such a clock, the two numbers about packets are chosen after the space (`Longway.missed`, `Longway.fast`). All limits of `Clockinside` stay. -/
namespace Longclock
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anypart Manystarts Manytones Clockbeside

section parts
variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ}

/-- The packet at the start is zero at places further than `R` from its middle in one direction. -/
theorem lens_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) (a k : ι → ℝ) (l : List ι) {q : ι → ℝ} (hq : ∃ i, R < |q i - a i|) : lens K R M₀ a k l q = 0 := by
  have h := lens_size K R M₀ a k l q
  rw [share_out R0 K M₀ l (x := q - a) (box_far R0 hq)] at h
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

/-- A continuous state seen through the packet can be integrated. -/
theorem seen_fits {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (a k : ι → ℝ) (l : List ι) : Integrable fun q => lens K R M₀ a k l q • Ψ q := by
  refine ((lens_cont K R M₀ a k l).smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall a R) fun q hq => ?_)
  have far : ∃ i, R < |q i - a i| := by
    by_contra no
    push_neg at no
    exact hq (Metric.mem_closedBall.mpr ((dist_pi_le_iff R0.le).mpr fun i => by rw [Real.dist_eq]; exact no i))
  rw [lens_out R0 K M₀ a k l far, zero_smul]

omit [Fintype ι] in
/-- One level of a state of body and clock is continuous. -/
theorem piece {Ψ : (ι → ℝ) → Both m Y} (cΨ : Continuous Ψ) (j : Fin m) : Continuous fun q => Ψ q j := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) j).continuous.comp cΨ

/-- What the packet says of a state of body and clock is, level by level, what it says of this level. -/
theorem part [CompleteSpace Y] {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) {Ψ : (ι → ℝ) → Both m Y} (cΨ : Continuous Ψ) (a k : ι → ℝ) (l : List ι) (j : Fin m) : begun K R M₀ Ψ a k l j = begun K R M₀ (fun q => Ψ q j) a k l := by
  rw [begun_lens, begun_lens]
  exact ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) j).integral_comp_comm (seen_fits R0 K M₀ cΨ a k l)).symm

/-- The square of what the packet says of a state of body and clock is the sum over the levels. -/
theorem norm_parts [CompleteSpace Y] {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : ι → ι → ℂ) {Ψ : (ι → ℝ) → Both m Y} (cΨ : Continuous Ψ) (a k : ι → ℝ) : ‖begun K R M₀ Ψ a k []‖ ^ 2 = ∑ j, ‖begun K R M₀ (fun q => Ψ q j) a k []‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ => by rw [part R0 K M₀ cΨ a k [] j]

/-- The integral of the square of a state of body and clock is the sum over the levels. -/
theorem split {f : (ι → ℝ) → Both m Y} {B : Set (ι → ℝ)} (meas : ∀ j, AEStronglyMeasurable (fun q => f q j) (volume.restrict B)) (i : IntegrableOn (fun q => ‖f q‖ ^ 2) B) :
    (∀ j, IntegrableOn (fun q => ‖f q j‖ ^ 2) B) ∧ ∫ q in B, ‖f q‖ ^ 2 = ∑ j, ∫ q in B, ‖f q j‖ ^ 2 := by
  have each : ∀ j, IntegrableOn (fun q => ‖f q j‖ ^ 2) B := fun j => Integrable.mono' i ((meas j).norm.pow 2) (.of_forall fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun j => ‖f q j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  refine ⟨each, ?_⟩
  rw [← integral_finset_sum _ fun j _ => each j]
  exact integral_congr_ae (.of_forall fun q => PiLp.norm_sq_eq_of_L2 _ _)

/-- **The number of `Longway.Missed` for the rest alone is right for the rest with a clock of any number of levels.** The squares of the answers and of the state are sums over the levels of the clock, and the inequality holds for each level. -/
theorem missed_both [CompleteSpace Y] {M₀ : ι → ι → ℂ} {R c K₁ : ℝ} (R0 : 0 < R) (h : Longway.Missed Y M₀ R c K₁) (m : ℕ) : Longway.Missed (Both m Y) M₀ R c K₁ := by
  intro K hK Ψ cΨ a₀ k₀ Q cQ F hF
  have H := fun j : Fin m => h K hK (fun q => Ψ q j) (piece cΨ j) a₀ k₀ Q cQ F hF
  have np := fun (a k : ι → ℝ) => norm_parts R0 K M₀ cΨ a k
  refine ⟨fun m' => (summable_sum fun j _ => (H j).1 m').congr fun n => (np _ _).symm, ?_⟩
  obtain ⟨-, e⟩ := split (f := Ψ) (B := Q) (fun j => (piece cΨ j).aestronglyMeasurable) ((cΨ.norm.pow 2).continuousOn.integrableOn_compact cQ)
  rw [e, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => (H j).2).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m' _ => (Summable.tsum_finsetSum fun j _ => (H j).1 m').symm.trans (tsum_congr fun n => (np _ _).symm)

variable [DecidableEq ι]

/-- **The number of `Longway.Fast` for the rest alone is right for the rest with a clock of any number of levels.** -/
theorem fast_both [CompleteSpace Y] {M₀ : ι → ι → ℂ} {R C : ℝ} (R0 : 0 < R) (h : Longway.Fast Y M₀ R C) (m : ℕ) : Longway.Fast (Both m Y) M₀ R C := by
  intro K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ F B mB BU iB iB₁ inside
  have cj : ∀ (i : ι) (j : Fin m), ContinuousOn (fun q => Ψ₁ i q j) U := fun i j => (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) j).continuous.comp_continuousOn (cΨ₁ i)
  obtain ⟨i0, e0⟩ := split (f := Ψ) (B := B) (fun j => (piece cΨ j).aestronglyMeasurable) iB
  have s1 := fun i => split (f := Ψ₁ i) (B := B) (fun j => ((cj i j).mono BU).aestronglyMeasurable mB) (iB₁ i)
  have H := fun j : Fin m => h K K1 U (fun q => Ψ q j) (fun i q => Ψ₁ i q j) Uo (piece cΨ j) (fun i => cj i j) (fun i q hq => ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (slope i q hq)) a₀ k₀ F B mB BU (i0 j) (fun i => (s1 i).1 j) inside
  have left : ∑ z ∈ F, (∑ i, push K R k₀ z.2 i ^ 2) * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 = ∑ j, ∑ z ∈ F, (∑ i, push K R k₀ z.2 i ^ 2) * ‖begun K R M₀ (fun q => Ψ q j) (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [norm_parts R0 K M₀ cΨ, Finset.mul_sum]
  have slopes : ∀ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 = ∑ j, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q j‖ ^ 2 := fun i => by
    simp only [norm_smul, mul_pow]
    rw [integral_const_mul, (s1 i).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  have slopes' : ∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 = ∑ j, ∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q j‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => slopes i
  rw [left, e0, slopes']
  refine (Finset.sum_le_sum fun j _ => H j).trans (le_of_eq ?_)
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
end parts

section start
open Fieldlocal Fieldexists Fieldwaves Anystart
open Fieldenergy (join join_place join_cont)
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- How much there is of the start below the field `R₀`. -/
noncomputable def under (R₀ : ℝ) (φ φ₁ : (Fin n → ℝ) → W) : ℝ := ∫ f in disc n R₀, (‖φ₁ f‖ ^ 2 + ‖φ f‖ ^ 2)

/-- A bound for the start and its slopes below the field `R₁`. -/
noncomputable def onefold (R₁ : ℝ) (S : (Fin n → ℝ) → ℝ) (φ φ₁ : (Fin n → ℝ) → W) : ℝ := ∫ f in disc n R₁, (‖φ₁ f‖ ^ 2 + ∑ x, rough₁ S φ x f ^ 2 + ‖φ f‖ ^ 2)

/-- A bound for the slopes of the slopes of the start below the field `R₁`. -/
noncomputable def twofold (R₁ : ℝ) (S : (Fin n → ℝ) → ℝ) (φ φ₁ : (Fin n → ℝ) → W) : ℝ := ∑ x : Fin n, ∫ f in disc n R₁, ∑ i, rough S φ φ₁ x i f ^ 2

/-- **`Anystart.bounded_start` with its numbers written out.** The numbers `P` and `Θ` are made of three integrals of the norms of the start and of its slopes. -/
theorem bounded_with {R₀ : ℝ} {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → W} (sS : ContDiff ℝ 2 S) (sφ : ContDiff ℝ 2 φ) (sφ₁ : ContDiff ℝ 1 φ₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (φ f ≠ 0 ∨ φ₁ f ≠ 0)) (R₁ : ℝ)
    {K a₀ : ℝ} (K1 : 1 ≤ K) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (t : Two Ψ Ψ₁ Ψ₂)
    (d₀ : ∀ f, Ψ (join a₀ f) = fast K S φ f) (d₁ : ∀ f, Ψ₁ 0 (join a₀ f) = (Complex.I * K) • fast K S φ₁ f) : Fieldwide.Bounded K a₀ R₀ R₁ √(twofold R₁ S φ φ₁ / under R₀ φ φ₁) (onefold R₁ S φ φ₁ / under R₀ φ φ₁) Ψ Ψ₁ Ψ₂ := by
  have c := sφ.continuous
  have c₁ := sφ₁.continuous
  have cg : Continuous fun f => ‖φ₁ f‖ ^ 2 + ‖φ f‖ ^ 2 := by fun_prop
  have fits : ∀ {g : (Fin n → ℝ) → ℝ} (r : ℝ), Continuous g → IntegrableOn g (disc n r) := fun r h => h.continuousOn.integrableOn_compact (disc_compact r)
  unfold twofold onefold under
  obtain ⟨G, hG⟩ : ∃ G, G = ∫ f in disc n R₀, (‖φ₁ f‖ ^ 2 + ‖φ f‖ ^ 2) := ⟨_, rfl⟩
  have G0 : 0 < G := by
    obtain ⟨f, hf, h⟩ := some
    rw [hG, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun f => by positivity) (fits R₀ cg)]
    have o : IsOpen ({f : Fin n → ℝ | ∑ x, f x ^ 2 < R₀ ^ 2} ∩ {f | ‖φ₁ f‖ ^ 2 + ‖φ f‖ ^ 2 ≠ 0}) := (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_ne_fun cg continuous_const)
    refine (o.measure_pos volume ⟨f, hf, ?_⟩).trans_le (measure_mono fun f hf => ⟨hf.2, le_of_lt (show ∑ x, f x ^ 2 < R₀ ^ 2 from hf.1)⟩)
    show ‖φ₁ f‖ ^ 2 + ‖φ f‖ ^ 2 ≠ 0
    rcases h with h | h
    · have := norm_pos_iff.mpr h; positivity
    · have := norm_pos_iff.mpr h; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ x : Fin n, ∫ f in disc n R₁, ∑ i, rough S φ φ₁ x i f ^ 2 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact Finset.sum_nonneg fun x _ => integral_nonneg fun f => Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ f in disc n R₁, (‖φ₁ f‖ ^ 2 + ∑ x, rough₁ S φ x f ^ 2 + ‖φ f‖ ^ 2) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact integral_nonneg fun f => by positivity
  rw [← hG, ← hD, ← hB]
  have cr := fun x i => rough_cont sS sφ sφ₁ x i
  have cr₁ := fun x => rough₁_cont (sS.of_le one_le_two) (sφ.of_le one_le_two) x
  have K0 : 0 < K := by linarith
  have c0 := t.cont
  have c1 := t.cont₁
  have c2 := t.cont₂
  have h0 : ∀ f, K⁻¹ ^ 2 * ‖Ψ₁ 0 (join a₀ f)‖ ^ 2 = ‖φ₁ f‖ ^ 2 := fun f => by
    rw [d₁, norm_smul, fast_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos K0]
    field_simp
  have h4 : ∀ f, ‖Ψ (join a₀ f)‖ = ‖φ f‖ := fun f => by rw [d₀, fast_norm]
  have right : G ≤ ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2) := by
    rw [hG]
    refine integral_mono (fits R₀ cg) (fits R₀ (by fun_prop)) fun f => ?_
    have h1 : ‖Ψ₁ 0 (join a₀ f)‖ ^ 2 ≤ ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖Ψ₁ i (join a₀ f)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K⁻¹ ^ 2)
    have h3 := h0 f
    beta_reduce
    rw [h4]
    linarith
  constructor
  · calc _ ≤ B := by
          rw [hB]
          refine integral_mono (fits R₁ (by fun_prop)) (fits R₁ (by fun_prop)) fun f => ?_
          beta_reduce
          rw [h4, Fin.sum_univ_succ, mul_add, h0, Finset.mul_sum]
          refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)) le_rfl
          rw [first_slope (sS.of_le one_le_two) (sφ.of_le one_le_two) t d₀, fast_norm]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (slow_le K1 S φ x f) 2) (by positivity : 0 ≤ K⁻¹ ^ 2)
          refine this.trans (le_of_eq ?_)
          field_simp
      _ = B / G * G := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left right (div_nonneg B0 G0.le)
  · rw [Real.sq_sqrt (div_nonneg D0 G0.le)]
    calc _ ≤ D := by
          rw [hD]
          refine Finset.sum_le_sum fun x _ => integral_mono (fits R₁ (by fun_prop)) (fits R₁ (continuous_finset_sum _ fun i _ => (cr x i).pow 2)) fun f => ?_
          beta_reduce
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (start_rough K1 sS sφ sφ₁ t d₀ d₁ x i f) 2) (by positivity : 0 ≤ K⁻¹ ^ 4)
          refine this.trans (le_of_eq ?_)
          field_simp
      _ = D / G * G := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left right (div_nonneg D0 G0.le)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ}

/-- A smooth start of the rest, with the clock set, is a smooth start of rest and clock. -/
theorem set_smooth {k : WithTop ℕ∞} {y : (Fin n → ℝ) → Y} (s : ContDiff ℝ k y) : ContDiff ℝ k fun f => Clockbeside.set m (y f) := ((Clockbeside.set m (V := Y)).restrictScalars ℝ).contDiff.comp s

/-- Setting the clock commutes with the slope along a field. -/
theorem lean_set {y : (Fin n → ℝ) → Y} (d : Differentiable ℝ y) (x : Fin n) (f : Fin n → ℝ) : lean x (fun f => Clockbeside.set m (y f)) f = Clockbeside.set m (lean x y f) := by
  have h := (((Clockbeside.set m (V := Y)).restrictScalars ℝ).hasFDerivAt.comp f (d f).hasFDerivAt).fderiv
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] Both m Y => L (along x)) h

/-- Setting the clock does not change this bound for the slopes of the start. -/
theorem rough₁_set (m0 : 0 < m) {y : (Fin n → ℝ) → Y} (d : Differentiable ℝ y) (S : (Fin n → ℝ) → ℝ) (x : Fin n) (f : Fin n → ℝ) : rough₁ S (fun f => Clockbeside.set m (y f)) x f = rough₁ S y x f := by
  simp only [rough₁, lean_set d, set_norm m0]

/-- Setting the clock does not change this bound for the slopes of the start. -/
theorem rough₂_set (m0 : 0 < m) {y : (Fin n → ℝ) → Y} (sy : ContDiff ℝ 2 y) (S : (Fin n → ℝ) → ℝ) (y' x : Fin n) (f : Fin n → ℝ) : rough₂ S (fun f => Clockbeside.set m (y f)) y' x f = rough₂ S y y' x f := by
  have d : Differentiable ℝ y := sy.differentiable (by norm_num)
  have d' : Differentiable ℝ (lean y' y) := (lean_smooth (m := 1) sy y').differentiable (by norm_num)
  have e : lean y' (fun f => Clockbeside.set m (y f)) = fun f => Clockbeside.set m (lean y' y f) := funext fun f => lean_set d y' f
  simp only [rough₂, e, lean_set d, lean_set d', set_norm m0]

/-- Setting the clock does not change this bound for the slopes of the start. -/
theorem rough_set (m0 : 0 < m) {y y₁ : (Fin n → ℝ) → Y} (sy : ContDiff ℝ 2 y) (sy₁ : ContDiff ℝ 1 y₁) (S : (Fin n → ℝ) → ℝ) (x : Fin n) (i : Fin (n + 1)) (f : Fin n → ℝ) :
    rough S (fun f => Clockbeside.set m (y f)) (fun f => Clockbeside.set m (y₁ f)) x i f = rough S y y₁ x i f := by
  refine Fin.cases ?_ (fun y' => ?_) i
  · simp only [rough, Fin.cases_zero, rough₁_set m0 (sy₁.differentiable le_rfl)]
  · simp only [rough, Fin.cases_succ, rough₂_set m0 sy]

/-- **The condition at the one size holds for every clock with the same numbers.** The start of the rest is `exp (i K S) y` with the slope `i K exp (i K S) y₁`, and the clock is set with all its levels equally strong. Then the numbers `P` and `Θ` of `Fieldwide.Bounded` do not depend on the number `m` of levels: they are made of the norms of `y`, `y₁` and their slopes. -/
theorem clock_bounded {R₀ : ℝ} {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ 2 S) (sy : ContDiff ℝ 2 y) (sy₁ : ContDiff ℝ 1 y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0)) (R₁ : ℝ) :
    ∃ P Θ : ℝ, ∀ m : ℕ, 0 < m → ∀ K a₀ : ℝ, 1 ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → Both m Y) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y), Two Ψ Ψ₁ Ψ₂ →
      (∀ f, Ψ (join a₀ f) = fast K S (fun f => Clockbeside.set m (y f)) f) → (∀ f, Ψ₁ 0 (join a₀ f) = (Complex.I * K) • fast K S (fun f => Clockbeside.set m (y₁ f)) f) → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ := by
  refine ⟨√(twofold R₁ S y y₁ / under R₀ y y₁), onefold R₁ S y y₁ / under R₀ y y₁, fun m m0 K a₀ K1 Ψ Ψ₁ Ψ₂ t d₀ d₁ => ?_⟩
  have ne : ∀ x : Y, x ≠ 0 → Clockbeside.set m x ≠ 0 := fun x h e => h (norm_eq_zero.mp (by rw [← set_norm m0, e, norm_zero]))
  have some' : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (Clockbeside.set m (y f) ≠ 0 ∨ Clockbeside.set m (y₁ f) ≠ 0) := by
    obtain ⟨f, hf, h⟩ := some
    exact ⟨f, hf, h.imp (ne _) (ne _)⟩
  have b := bounded_with (R₀ := R₀) sS (set_smooth sy) (set_smooth sy₁) some' R₁ K1 t d₀ d₁
  have e₁ : under R₀ (fun f => Clockbeside.set m (y f)) (fun f => Clockbeside.set m (y₁ f)) = under R₀ y y₁ := by simp only [under, set_norm m0]
  have e₂ : onefold R₁ S (fun f => Clockbeside.set m (y f)) (fun f => Clockbeside.set m (y₁ f)) = onefold R₁ S y y₁ := by simp only [onefold, set_norm m0, rough₁_set m0 (sy.differentiable (by norm_num))]
  have e₃ : twofold R₁ S (fun f => Clockbeside.set m (y f)) (fun f => Clockbeside.set m (y₁ f)) = twofold R₁ S y y₁ := by simp only [twofold, rough_set m0 sy sy₁]
  rwa [e₁, e₂, e₃] at b
end start

/-- **As many steps as one wants.** For a time `t₀ > 0` and a number `s` of steps, every clock with `m` levels and the frequency `ω` for which `m ω` is large enough makes `s` steps of `2π / (m ω)` within the time `t₀`. -/
theorem many_steps {t₀ : ℝ} (t0 : 0 < t₀) (s : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ (m : ℕ) (ω : ℝ), B ≤ m * ω → s * (2 * Real.pi / (m * ω)) ≤ t₀ := by
  refine ⟨2 * Real.pi * s / t₀ + 1, by positivity, fun m ω h => ?_⟩
  have pos : 0 < (m : ℝ) * ω := lt_of_lt_of_le (by positivity) h
  have h1 : 2 * Real.pi * s / t₀ ≤ m * ω := by linarith
  rw [div_le_iff₀ t0] at h1
  rw [← mul_div_assoc, div_le_iff₀ pos]
  linarith

section cosmos
open Anyevolution Manystarts Mostof Mostgood Everyfield Allthrough Likeours Fieldexists Clockinside
open Fieldenergy (join)
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- **One time for every clock.** The universe is the one of `Clockinside.one_time`: like ours, with one size, and inside it a rest with the states `Y` and a clock with `m` levels and the frequency `ω`. The start at the size `a₀` is `exp (i K S) y` with the slope `i K exp (i K S) y₁` for the rest, and the clock is set. The start `S`, `y`, `y₁` is given. Then the room `R`, the part `c₀` and, for each `δ` and `ε`, the time `t₀ > 0` are chosen before the clock and before the energy `g` of the rest: for EVERY number `m` of levels, every frequency `ω` and every `g`, all of `Clockinside.one_time` holds with this `t₀`. So every good history lasts at least `t₀`, whatever the clock is. And for every number `s` of steps, each clock with `m ω` large enough makes `s` of its steps `2π / (m ω)` within `t₀`, so within every good history. -/
theorem every_clock {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      (∀ s : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (m : ℕ) (ω : ℝ), B ≤ m * ω → s * (2 * Real.pi / (m * ω)) ≤ t₀) ∧
      ∀ m : ℕ, m ≠ 0 → ∀ ω : ℝ, ω ≠ 0 → ∀ (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ), ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • Clockbeside.set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • Clockbeside.set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ x₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y, ∃ j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ, (∀ x ∈ G, Until (ours U Q D L k) (joint m g ω) α₁ β₁ t₀ τ q (start K R s₀ k₀ x) (j x) ∧ x₀ x = answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) ∧ ‖x₀ x 0‖ ^ 2 = heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
            ∀ F ⊆ G, ∀ σ, 0 ≤ σ → ∀ N : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ, (∀ x ∈ F, N x * σ ≤ j x * τ) →
              (∀ k : ℕ, (∀ x ∈ F, k ≤ N x) → ∀ b, ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 →
                |∑ x ∈ F, asked (hand Y m ω) B (x₀ x) σ (N x) (b + k * σ) - ∑ x ∈ F, moved self (hand Y m ω) B (x₀ x) σ (N x) b (k * σ)| ≤ ∑ x ∈ F, ends (hand Y m ω) (x₀ x) σ (N x) k b + 4 * η * (1 + 2 * η) * ∑ x ∈ F, N x * heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
              ∃ b, ∑ x ∈ F, ∑ i ∈ Finset.range (N x), ‖x₀ x (i * σ)‖ ^ 2 ≤ m * ∑ x ∈ F, asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (x₀ x) σ (N x) b := by
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, Θ, good⟩ := clock_bounded (R₀ := R₀) (sS.of_le two) (sy.of_le two) (sy₁.of_le one) some (√n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1)
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨R, R0', H⟩ := Longenough.every_state_at_rest (ours_smooth sU sQ D L k) v0 low rate P Θ a₁ a₂ w b₂ b₁ h₀ R0 hr le_rfl even₀ wide
  obtain ⟨c₁, K₁, c0, -, hm⟩ := Longway.missed (W := Y) M₀ R0'
  obtain ⟨C', C0', hf⟩ := Longway.fast (W := Y) wide even₀ R0'
  obtain ⟨c₀, c0', H⟩ := H c₁ C' c0 C0'
  refine ⟨R, c₀, R0', c0', fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, many_steps t0, fun m m0 ω ω0 g self τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H (Both m Y) K₁ (missed_both R0' hm m) (fast_both R0' hf m) (fun _ => joint m g ω) contDiff_const (fun _ => both_self self m ω) τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  obtain ⟨K₀', K1', J⟩ := Longenough.joined sU sQ U0 Q0 D0 L0 Λ0 (h := fun _ => joint m g ω) contDiff_const (fun _ => both_self self m ω) bend a₁ a₂ w b₂ b₁ h₀ R0 hr sS (set_smooth (m := m) sy) (set_smooth (m := m) sy₁)
    (by obtain ⟨f, hf, h⟩ := some
        have ne : ∀ x : Y, x ≠ 0 → Clockbeside.set m x ≠ 0 := fun x h e => h (norm_eq_zero.mp (by rw [← set_norm (Nat.pos_of_ne_zero m0), e, norm_zero]))
        exact ⟨f, hf, h.imp (ne _) (ne _)⟩)
    (fun K hK Ψ Ψ₁ Ψ₂ t d₀ d₁ => good m (Nat.pos_of_ne_zero m0) K a₀ hK Ψ Ψ₁ Ψ₂ t d₀ d₁) K1 H
  refine ⟨K₀', K1', fun K hK => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st, single, pos, H⟩ := J K hK
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, single, pos, fun s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := H s₀ k₀
  obtain ⟨x₀, j, hj, law⟩ := one_law (both_self self m ω) self τ0.le η0.le fun x hx => (hG x hx).2
  exact ⟨G, hG, sum, rest, x₀, j, hj, fun F sub σ σ0 N hN => ⟨fun k hk b B B1 => law _ (hand_moves m0 ω0 g) F sub σ σ0 N hN k hk b B B1, some_all m0 ω0 F x₀ σ N⟩⟩
end cosmos

#print axioms lens_out
#print axioms seen_fits
#print axioms piece
#print axioms part
#print axioms norm_parts
#print axioms split
#print axioms missed_both
#print axioms fast_both
#print axioms bounded_with
#print axioms set_smooth
#print axioms lean_set
#print axioms rough₁_set
#print axioms rough₂_set
#print axioms rough_set
#print axioms clock_bounded
#print axioms many_steps
#print axioms every_clock

end Longclock
