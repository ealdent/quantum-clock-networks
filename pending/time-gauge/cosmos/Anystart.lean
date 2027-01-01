import Likeours
import Fieldexists

/- **Every smooth start of a universe like ours belongs to one state, and this state tells time.**

The universe is the one of `Likeours`: one size `exp a`, the energy of empty space, light, matter at rest, curvature, and `n` fields that act on each other in any smooth way. A start is the state and its slope in the size at one size `a₀`, as functions of the fields: `exp (i K S) φ` and `i K exp (i K S) φ₁`. Here `S` is any real function and `φ`, `φ₁` are any functions with values in the other matter. With `S = 0` this is any start whose shape does not change with `K`. Sums of such waves with different `S` are covered too, as long as the sum keeps a fixed share of its parts below the field `R₀` for all large `K` (`sum_bounded`).

**What is proved.** For each such start with `2 n + 2` orders of slopes that is not zero everywhere there are numbers `P` and `Θ`, the same for all `K ≥ 1`, with which it meets the condition `Fieldwide.Bounded` (`bounded_start`). Nothing is asked about large fields: the start need not be small there. So two theorems can be joined (`every_start_tells_time`). For each large `K` there is exactly one state with this start that obeys the equation at all sizes. And nearly all of what this state says between two sizes and below a field `r` comes from starts of histories that tell the time of clocks at rest until the universe leaves a larger range of sizes. The state is not zero in this region (`state_there`), and the good starts lie in the same region as the others that are counted. The error is measured against the weight of the start that is counted (`lives_weight`).

**What this does not show.** All limits of `Likeours` and `Allthrough` stay: one size for all places, a finite number of fields, a bounded energy of the other matter, and a positive potential. How large `K` has to be depends on the start. The region of the fields in which the state is asked depends on the start through the radius `R₀`, which has to be large enough that the start is not zero below it. Nothing says which start is the one of our universe. The number `t₀` depends on the start. Starts whose shape changes with `K` are covered by `Likeours.time_in_every_state` if they meet `Fieldwide.Bounded` with numbers that do not depend on `K`; starts whose momenta grow faster than `K`, or that grow with the field like `exp (K f)`, are not. Each history has its own time, and nothing chooses one of them. -/
namespace Anystart
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Allthrough Likeours Fieldlocal Fieldexists Fieldwaves
open Fieldenergy (join join_place join_cont)

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem rough₁_cont {S : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → W} (sS : ContDiff ℝ 1 S) (sφ : ContDiff ℝ 1 φ) (x : Fin n) : Continuous (rough₁ S φ x) := by
  have a : Continuous (lean x S) := (lean_smooth (m := 0) (by simpa using sS) x).continuous
  have b : Continuous (lean x φ) := (lean_smooth (m := 0) (by simpa using sφ) x).continuous
  have c := sφ.continuous
  unfold rough₁
  fun_prop

/-- The slopes of the start along the fields. -/
theorem first_slope {K a₀ : ℝ} {S : (Fin n → ℝ) → ℝ} {φ : (Fin n → ℝ) → W} (sS : ContDiff ℝ 1 S) (sφ : ContDiff ℝ 1 φ) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (t : Two Ψ Ψ₁ Ψ₂) (d₀ : ∀ f, Ψ (join a₀ f) = fast K S φ f) (y : Fin n) (f : Fin n → ℝ) :
    Ψ₁ y.succ (join a₀ f) = fast K S (slow K S y φ) f := by
  have h1 : HasDerivAt (fun t : ℝ => Ψ (join a₀ (f + t • along y))) (Ψ₁ y.succ (join a₀ f)) 0 := by simpa only [join_place] using t.slope y.succ (join a₀ f)
  simp only [d₀] at h1
  exact h1.unique (fast_slope K sS (lean_slope sφ y) f)

/-- **Each smooth start meets the condition of the theorem, with numbers that do not depend on `K`.** The start need not be zero or small for large fields. `R₀` has to be so large that the start is not zero everywhere below it. -/
theorem bounded_start {R₀ : ℝ} {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → W} (sS : ContDiff ℝ 2 S) (sφ : ContDiff ℝ 2 φ) (sφ₁ : ContDiff ℝ 1 φ₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (φ f ≠ 0 ∨ φ₁ f ≠ 0)) (R₁ : ℝ) :
    ∃ P Θ : ℝ, ∀ {K a₀ : ℝ}, 1 ≤ K → ∀ {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}, Two Ψ Ψ₁ Ψ₂ →
      (∀ f, Ψ (join a₀ f) = fast K S φ f) → (∀ f, Ψ₁ 0 (join a₀ f) = (Complex.I * K) • fast K S φ₁ f) → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ := by
  have c := sφ.continuous
  have c₁ := sφ₁.continuous
  have cg : Continuous fun f => ‖φ₁ f‖ ^ 2 + ‖φ f‖ ^ 2 := by fun_prop
  have fits : ∀ {g : (Fin n → ℝ) → ℝ} (r : ℝ), Continuous g → IntegrableOn g (disc n r) := fun r h => h.continuousOn.integrableOn_compact (disc_compact r)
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
  have cr := fun x i => rough_cont sS sφ sφ₁ x i
  have cr₁ := fun x => rough₁_cont (sS.of_le one_le_two) (sφ.of_le one_le_two) x
  refine ⟨√(D / G), B / G, fun {K a₀} K1 {Ψ Ψ₁ Ψ₂} t d₀ d₁ => ?_⟩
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

/-- **A sum of states.** Let finitely many states each meet the condition at the size `a₀` with the numbers `P` and `Θ`. Let their sum keep at least the share `1 / c` of what they have together below the field `R₀`, so they do not cancel almost everywhere there. Then the sum meets the condition too, with larger numbers that do not depend on `K`. So waves `exp (i K S_j) φ_j` with different `S_j` can be added. -/
theorem sum_bounded {J : Type*} [Fintype J] {K a₀ R₀ R₁ P Θ c : ℝ} (Θ0 : 0 ≤ Θ) (c0 : 0 ≤ c) {Ψ : J → (Fin (n + 1) → ℝ) → W} {Ψ₁ : J → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : J → Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (t : ∀ j, Two (Ψ j) (Ψ₁ j) (Ψ₂ j)) (b : ∀ j, Fieldwide.Bounded K a₀ R₀ R₁ P Θ (Ψ j) (Ψ₁ j) (Ψ₂ j))
    (keep : ∑ j, ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ j i (join a₀ f)‖ ^ 2 + ‖Ψ j (join a₀ f)‖ ^ 2) ≤ c * ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖∑ j, Ψ₁ j i (join a₀ f)‖ ^ 2 + ‖∑ j, Ψ j (join a₀ f)‖ ^ 2)) :
    Fieldwide.Bounded K a₀ R₀ R₁ (P * √(Fintype.card J * c)) (Fintype.card J * c * Θ) (fun q => ∑ j, Ψ j q) (fun i q => ∑ j, Ψ₁ j i q) fun i x q => ∑ j, Ψ₂ j i x q := by
  have fits : ∀ {g : (Fin n → ℝ) → ℝ} (r : ℝ), Continuous g → IntegrableOn g (disc n r) := fun r h => h.continuousOn.integrableOn_compact (disc_compact r)
  have sq : ∀ w : J → W, ‖∑ j, w j‖ ^ 2 ≤ Fintype.card J * ∑ j, ‖w j‖ ^ 2 := fun w => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ w) 2
    refine this.trans ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) fun j => ‖w j‖
    simpa using this
  have N0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have c₀ := fun j => (t j).cont
  have c₁ := fun j => (t j).cont₁
  have c₂ := fun j => (t j).cont₂
  constructor
  · calc _ ≤ ∫ f in disc n R₁, Fintype.card J * ∑ j, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ j i (join a₀ f)‖ ^ 2 + ‖Ψ j (join a₀ f)‖ ^ 2) := by
          refine integral_mono (fits R₁ (by fun_prop)) (fits R₁ (by fun_prop)) fun f => ?_
          beta_reduce
          rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum (a := (Fintype.card J : ℝ))]
          exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sq _) (by positivity)) (sq _)
      _ = Fintype.card J * ∑ j, ∫ f in disc n R₁, (K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ j i (join a₀ f)‖ ^ 2 + ‖Ψ j (join a₀ f)‖ ^ 2) := by
          rw [integral_const_mul, integral_finset_sum _ fun j _ => fits R₁ (by fun_prop)]
      _ ≤ Fintype.card J * (Θ * (c * ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖∑ j, Ψ₁ j i (join a₀ f)‖ ^ 2 + ‖∑ j, Ψ j (join a₀ f)‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => (b j).bulk).trans ?_) N0
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left keep Θ0
      _ = _ := by ring
  · rw [mul_pow, Real.sq_sqrt (mul_nonneg N0 c0)]
    calc _ ≤ ∑ x : Fin n, ∫ f in disc n R₁, Fintype.card J * ∑ j, (K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ j i x.succ (join a₀ f)‖ ^ 2) := by
          refine Finset.sum_le_sum fun x _ => integral_mono (fits R₁ (by fun_prop)) (fits R₁ (by fun_prop)) fun f => ?_
          beta_reduce
          rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum (a := (Fintype.card J : ℝ))]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sq _) (by positivity)
      _ = Fintype.card J * ∑ j, ∑ x : Fin n, ∫ f in disc n R₁, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ j i x.succ (join a₀ f)‖ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_const_mul, integral_finset_sum _ fun j _ => fits R₁ (by fun_prop)]
      _ ≤ Fintype.card J * (P ^ 2 * (c * ∫ f in disc n R₀, (K⁻¹ ^ 2 * ∑ i, ‖∑ j, Ψ₁ j i (join a₀ f)‖ ^ 2 + ‖∑ j, Ψ j (join a₀ f)‖ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => (b j).momenta).trans ?_) N0
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left keep (sq_nonneg P)
      _ = _ := by ring

/-- **The error is measured against the weight that is counted.** For a good start the square of the answer at the first moment is the weight `heft` of this start. -/
theorem lives_weight {V : (Fin (n + 1) → ℝ) → ℝ} {h : ℝ → W →L[ℂ] W} {α₁ β₁ t₀ : ℝ} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {δ τ R η : ℝ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → W} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (τ0 : 0 ≤ τ)
    (l : Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z) : ∃ j : ℕ, t₀ < (j + 1) * τ ∧ Schrodinger (fun s => h (q j z s 0)) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z) ∧ ‖answer K R (q j) (p j) (M j) (c j) (A j) Ψ z 0‖ ^ 2 = heft K R M₀ Ψ z := by
  obtain ⟨-, t, q', p', -, q0, -, -, -, long, j, -, lt, same, -, p0, -, m0, c0, a0, time⟩ := l
  have e : answer K R (q j) (p j) (M j) (c j) (A j) Ψ z 0 = beside K R (q j z) (p j z) (M j z) (c j z) (A j z) Ψ 0 [] := by
    simp [answer, told, beside, front]
  refine ⟨j, long.trans_lt lt, time, ?_⟩
  rw [e, begun_is (by rw [same 0 ⟨le_rfl, by positivity⟩, q0]) p0 m0 c0 a0, heft]

/-- **The state is not zero in the region where it is asked.** The potential is positive between the sizes `α` and `β` (`Fieldflow.Tame`). For all large `K`, a state that obeys the equation, meets `Fieldwide.Bounded` at the size `a₀`, and is not zero at some field below `R₀` there (itself or its slope in the size), has a positive integral of `‖Ψ‖²` over the sizes from `α'` to `β'` and the fields of at most `r`. So the lower bound for the good starts in `every_start_tells_time` is not zero. -/
theorem state_there [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {α α' β' β v C a₀ R₀ R₁ r : ℝ} (P Θ : ℝ) (flat : Fieldflow.Tame α β v C V E) (h₀ : a₀ ∈ Icc α β) (lt : α < β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁) :
    ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → (∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (Ψ (join a₀ f) ≠ 0 ∨ Ψ₁ 0 (join a₀ f) ≠ 0)) → 0 < ∫ q in box α' β' r, ‖Ψ q‖ ^ 2 := by
  have d0 : 0 < β - α := by linarith
  obtain ⟨L, Kₑ, L0, K1, near⟩ := Fieldwide.wide (P := P) (Θ := Θ) (r₂ := R₀ + 2 * (β - α) + 4) (R₁ := R₁) flat h₀ hα w hβ R0 (by linarith) (le_trans (le_of_eq (by ring)) hR)
  rw [← hr] at near
  refine ⟨Kₑ, K1, fun K hK Ψ Ψ₁ Ψ₂ so st ⟨f, hf, ne⟩ => ?_⟩
  have K0 : (K : ℂ) ≠ 0 := by
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this.ne'
  have le := near K hK Ψ Ψ₁ Ψ₂ so st
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  obtain ⟨g, hg⟩ : ∃ g : (Fin (n + 1) → ℝ) → ℝ, g = fun q => ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; fun_prop
  have g0 : ∀ q, 0 ≤ g q := fun q => by rw [hg]; positivity
  have at₀ : g (join a₀ f) ≠ 0 := by
    have s0 : 0 ≤ ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i (join a₀ f)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have one : ‖(K : ℂ)⁻¹ • Ψ₁ 0 (join a₀ f)‖ ^ 2 ≤ ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i (join a₀ f)‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖(K : ℂ)⁻¹ • Ψ₁ i (join a₀ f)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    rw [hg]
    rcases ne with ne | ne
    · have := norm_pos_iff.mpr ne
      positivity
    · have := norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero K0) ne)
      have : 0 < ‖(K : ℂ)⁻¹ • Ψ₁ 0 (join a₀ f)‖ ^ 2 := by positivity
      have := sq_nonneg ‖Ψ (join a₀ f)‖
      exact (by linarith : 0 < ‖Ψ (join a₀ f)‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i (join a₀ f)‖ ^ 2).ne'
  obtain ⟨a, ha, haI⟩ : ∃ a, g (join a f) ≠ 0 ∧ a ∈ Ioo α β := by
    have o : IsOpen {a : ℝ | g (join a f) ≠ 0} := isOpen_ne_fun (cg.comp (join_cont continuous_id continuous_const)) continuous_const
    have cl : a₀ ∈ closure (Ioo α β) := by rw [closure_Ioo lt.ne]; exact h₀
    exact mem_closure_iff.mp cl _ o at₀
  have small : ∀ x, |f x| < R₀ + 2 * (β - α) + 4 := fun x => by
    have : f x ^ 2 < R₀ ^ 2 := (Finset.single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans_lt hf
    have := abs_lt_of_sq_lt_sq this R0
    linarith
  have pos : 0 < ∫ q in box α β (R₀ + 2 * (β - α) + 4), g q := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall g0) (cg.continuousOn.integrableOn_compact (box_compact _ _ _))]
    have o : IsOpen ({q : Fin (n + 1) → ℝ | g q ≠ 0} ∩ Fieldway.room α β (R₀ + 2 * (β - α) + 4)) := (isOpen_ne_fun cg continuous_const).inter (Fieldway.room_open _ _ _)
    exact (o.measure_pos volume ⟨join a f, ha, haI, fun x => small x⟩).trans_le (measure_mono fun q hq => ⟨hq.1, Fieldway.room_box _ _ _ hq.2⟩)
  by_contra no
  have z : ∫ q in box α' β' r, ‖Ψ q‖ ^ 2 = 0 := le_antisymm (not_lt.mp no) (integral_nonneg fun _ => sq_nonneg _)
  have le' : ∫ q in box α β (R₀ + 2 * (β - α) + 4), g q ≤ L * ∫ q in box α' β' r, ‖Ψ q‖ ^ 2 := by rw [hg]; exact le
  rw [z, mul_zero] at le'
  linarith

/-- **Every smooth start of a universe like ours belongs to exactly one state, and this state tells time.** The universe is the one of `Likeours.time_in_every_state`. Take any real function `S` of the fields and any two functions `φ` and `φ₁` with values in the other matter, with `2 n + 2` orders of slopes. One of them is not zero at some place below the field `R₀`. Nothing else is asked; for large fields they can do anything. For every large `K` there is a state that obeys the equation without time at all sizes, is `exp (i K S) φ` at the size `a₀` and has the slope `i K exp (i K S) φ₁` there, and there is only one. The state is not zero between the sizes `α₂` and `β₂` and below the field `r`. Nearly all of what it says there comes from starts that tell the time of clocks at rest until the universe leaves the range from `α₁` to `β₁`, and this takes at least the time `t₀`. These starts have places in the same region, with fields of at most `r + 1`, as the others that are counted. -/
theorem every_start_tells_time [CompleteSpace W] {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → W} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sφ : ContDiff ℝ (2 * n + 2 : ℕ) φ) (sφ₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (φ f ≠ 0 ∨ φ₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • φ f ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • φ₁ f) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, Θ, good⟩ := bounded_start (R₀ := R₀) (sS.of_le two) (sφ.of_le two) (sφ₁.of_le one) some (√n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1)
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨C, flat⟩ := content_flat ((ours_smooth sU sQ D L k).of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  obtain ⟨K₁, -, there⟩ := state_there (r := r) P Θ flat h₀ (by linarith) (a₁.trans a₂).le w (b₂.trans b₁).le R0 hr le_rfl
  obtain ⟨R, c₀, R0', c0, H⟩ := time_in_every_state sU sQ U0 Q0 D0 L0 Λ0 sh self bend P Θ a₁ a₂ w b₂ b₁ h₀ R0 hr le_rfl even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨max K₀ K₁, K1.trans (le_max_left _ _), fun K hK' => ?_⟩
  have hK := (le_max_left _ _).trans hK'
  have K0 : K ≠ 0 := by linarith
  have sV : ContDiff ℝ (2 * n + 2 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have sE : ContDiff ℝ (2 * n + 2 : ℕ) (content (n := n) h) := content_smooth (sh.of_le (by norm_cast; omega))
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st⟩ := every_start K0 sV sE a₀ (fast_smooth K sS sφ) ((fast_smooth K sS sφ₁).const_smul (Complex.I * (K : ℂ)))
  have b := good (K1.trans hK) ((same_equation K0).mp so).1 (fun f => (st f).1) fun f => (st f).2
  have ne : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (Ψ (join a₀ f) ≠ 0 ∨ Ψ₁ 0 (join a₀ f) ≠ 0) := by
    obtain ⟨f, hf, h⟩ := some
    have K' : Complex.I * (K : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast K0)
    refine ⟨f, hf, h.imp (fun h => ?_) fun h => ?_⟩
    · rw [(st f).1]; exact smul_ne_zero (Complex.exp_ne_zero _) h
    · rw [(st f).2]; exact smul_ne_zero K' (smul_ne_zero (Complex.exp_ne_zero _) h)
  exact ⟨Ψ, Ψ₁, Ψ₂, so, st, fun Ψ' Ψ₁' Ψ₂' so' st' => (only_one K0 sV.continuous sE.continuous so' so st').1, there K ((le_max_right _ _).trans hK') Ψ Ψ₁ Ψ₂ so b ne, H K hK Ψ Ψ₁ Ψ₂ so b⟩

#print axioms rough₁_cont
#print axioms first_slope
#print axioms bounded_start
#print axioms sum_bounded
#print axioms lives_weight
#print axioms state_there
#print axioms every_start_tells_time
end Anystart
