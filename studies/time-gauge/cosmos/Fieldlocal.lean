import Fieldbalance

/- **Bounds for the energy of a state in balls of field values.**

The sizes `a` lie in the range from `α` to `β`, and `disc n ρ` is the ball of field values with `∑ f x ^ 2 ≤ ρ ^ 2`. The energy `dens` and the conditions on the potential (`Firm`) are those of `Fieldenergy`.

**What is proved.** The energy in a ball at one size is at most a fixed number times the energy in a larger ball at any other size of the range. The radius has to grow by the difference of the two sizes and a small margin (`nearby`). The same holds for the energy of the slopes along the field (`slopes_near`). The bounds do not depend on `κ`. Nothing is asked of the state outside the larger ball, and nothing at infinity.

**What this does not show.** The numbers grow with the radius and with the length of the range, and no good values are given. That solutions exist is not shown. -/
namespace Fieldlocal
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance

variable {n : ℕ}

/-! ### Part A. Balls of field values -/

/-- The field values with `∑ f x ^ 2 ≤ ρ ^ 2`. -/
def disc (n : ℕ) (ρ : ℝ) : Set (Fin n → ℝ) := {f | ∑ x, f x ^ 2 ≤ ρ ^ 2}

/-- In the ball each value is at most the radius. -/
theorem disc_each {ρ : ℝ} (ρ0 : 0 ≤ ρ) {f : Fin n → ℝ} (hf : f ∈ disc n ρ) (x : Fin n) : |f x| ≤ ρ :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans hf) ρ0

/-- A ball is in the box with the same radius. -/
theorem disc_sub {ρ : ℝ} (ρ0 : 0 ≤ ρ) : disc n ρ ⊆ Metric.closedBall 0 ρ := fun f hf => by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ρ0]
  exact disc_each ρ0 hf

/-- A larger radius gives a larger ball. -/
theorem disc_mono {s ρ : ℝ} (s0 : 0 ≤ s) (h : s ≤ ρ) : disc n s ⊆ disc n ρ := fun _ hf => le_trans hf (pow_le_pow_left₀ s0 h 2)

/-- A ball is closed and bounded. -/
theorem disc_compact (ρ : ℝ) : IsCompact (disc n ρ) := by
  have e : disc n ρ = disc n |ρ| := by simp [disc]
  rw [e]
  exact (isCompact_closedBall 0 |ρ|).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) (disc_sub (abs_nonneg ρ))

/-- A box of field values is in a ball. -/
theorem box_disc {r : ℝ} (r0 : 0 ≤ r) : Metric.closedBall (0 : Fin n → ℝ) r ⊆ disc n (√n * r) := fun f hf => by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg r0] at hf
  show ∑ x, f x ^ 2 ≤ (√n * r) ^ 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ x, f x ^ 2 ≤ ∑ _x : Fin n, r ^ 2 := Finset.sum_le_sum fun x _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    _ = n * r ^ 2 := by simp

/-- A step along the field leads at most into a larger ball. -/
theorem disc_step {ρ h : ℝ} (ρ0 : 0 ≤ ρ) {f : Fin n → ℝ} (hf : f ∈ disc n ρ) (x : Fin n) : f + h • along x ∈ disc n (ρ + |h|) := by
  have e : ∑ y, (f + h • along x) y ^ 2 = ∑ y, f y ^ 2 + 2 * (h * f x) + h ^ 2 := by
    have : ∀ y, (f + h • along x) y ^ 2 = f y ^ 2 + (if y = x then 2 * (h * f y) + h ^ 2 else 0) := fun y => by
      by_cases hy : y = x
      · subst hy; simp [along]; ring
      · simp [along, hy]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  show ∑ y, (f + h • along x) y ^ 2 ≤ (ρ + |h|) ^ 2
  have h1 : h * f x ≤ |h| * ρ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (disc_each ρ0 hf x) (abs_nonneg h))
  have h2 : ∑ y, f y ^ 2 ≤ ρ ^ 2 := hf
  rw [e, add_sq, sq_abs]
  linarith

/-- A sum over a ball, moved by a step, is at most the sum over the larger ball. -/
theorem disc_shift {ρ h : ℝ} (ρ0 : 0 ≤ ρ) (x : Fin n) {G : (Fin n → ℝ) → ℝ} (cG : Continuous G) (G0 : ∀ f, 0 ≤ G f) : ∫ f in disc n ρ, G (f + h • along x) ≤ ∫ f in disc n (ρ + |h|), G f := by
  have m := fun s => (disc_compact (n := n) s).measurableSet
  have i₁ : Integrable ((disc n ρ).indicator fun f => G (f + h • along x)) := (integrable_indicator_iff (m _)).mpr ((by fun_prop : Continuous fun f => G (f + h • along x)).continuousOn.integrableOn_compact (disc_compact _))
  have i₂ : Integrable ((disc n (ρ + |h|)).indicator G) := (integrable_indicator_iff (m _)).mpr (cG.continuousOn.integrableOn_compact (disc_compact _))
  rw [← integral_indicator (m _), ← integral_indicator (m _), ← integral_add_right_eq_self ((disc n (ρ + |h|)).indicator G) (h • along x)]
  refine integral_mono i₁ (i₂.comp_add_right _) fun f => ?_
  by_cases hf : f ∈ disc n ρ
  · show (disc n ρ).indicator _ f ≤ (disc n (ρ + |h|)).indicator G (f + h • along x)
    rw [indicator_of_mem hf, indicator_of_mem (disc_step ρ0 hf x)]
  · show (disc n ρ).indicator _ f ≤ _
    rw [indicator_of_notMem hf]
    exact indicator_nonneg (fun _ _ => G0 _) _

/-- The weight of a ball with the radius `R`. It is zero outside the ball. -/
noncomputable def bump (R : ℝ) (f : Fin n → ℝ) : ℝ := max (R ^ 2 - ∑ x, f x ^ 2) 0 ^ 2

/-- The weight is continuous. -/
@[fun_prop] theorem bump_cont (R : ℝ) : Continuous (bump (n := n) R) := by unfold bump; fun_prop

/-- The weight is not negative. -/
theorem bump_pos (R : ℝ) (f : Fin n → ℝ) : 0 ≤ bump R f := sq_nonneg _

/-- Outside the ball the weight is zero. -/
theorem bump_out {R : ℝ} {f : Fin n → ℝ} (hf : f ∉ disc n R) : bump R f = 0 := by
  have : R ^ 2 < ∑ x, f x ^ 2 := not_le.mp hf
  rw [bump, max_eq_right (by linarith), zero_pow two_ne_zero]

/-- The weight is at most `R ^ 4`. -/
theorem bump_up {R : ℝ} (f : Fin n → ℝ) : bump R f ≤ R ^ 4 := by
  have s0 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc bump R f ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (sq_nonneg R)) 2
    _ = R ^ 4 := by ring

/-- At the distance `g` from the edge the weight is at least `g ^ 4`. -/
theorem bump_low {s g R : ℝ} (s0 : 0 ≤ s) (g0 : 0 ≤ g) (h : s + g ≤ R) {f : Fin n → ℝ} (hf : f ∈ disc n s) : g ^ 4 ≤ bump R f := by
  have h1 : ∑ x, f x ^ 2 ≤ s ^ 2 := hf
  have h2 : (s + g) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  calc g ^ 4 = (g ^ 2) ^ 2 := by ring
    _ ≤ bump R f := pow_le_pow_left₀ (sq_nonneg g) (le_max_of_le_left (by nlinarith [mul_nonneg s0 g0])) 2

/-- The sum over a smaller ball, by the sum with the weight. -/
theorem low_sum {s g R ρ : ℝ} (s0 : 0 ≤ s) (g0 : 0 ≤ g) (h : s + g ≤ R) (hR : R ≤ ρ) {G : (Fin n → ℝ) → ℝ} (cG : Continuous G) (G0 : ∀ f, 0 ≤ G f) : g ^ 4 * ∫ f in disc n s, G f ≤ ∫ f in disc n ρ, bump R f * G f := by
  have c : Continuous fun f => bump R f * G f := by fun_prop
  rw [← integral_const_mul]
  refine (setIntegral_mono_on ((continuous_const.mul cG : Continuous fun f => g ^ 4 * G f).continuousOn.integrableOn_compact (disc_compact s)) (c.continuousOn.integrableOn_compact (disc_compact s)) (disc_compact s).measurableSet fun f hf => mul_le_mul_of_nonneg_right (bump_low s0 g0 h hf) (G0 f)).trans ?_
  exact setIntegral_mono_set (c.continuousOn.integrableOn_compact (disc_compact ρ)) (Filter.Eventually.of_forall fun f => mul_nonneg (bump_pos R f) (G0 f)) (disc_mono s0 (by linarith)).eventuallyLE

/-- The sum with the weight, by the sum over the ball. -/
theorem up_sum {R ρ : ℝ} (R0 : 0 ≤ R) (hR : R ≤ ρ) {G : (Fin n → ℝ) → ℝ} (cG : Continuous G) (G0 : ∀ f, 0 ≤ G f) : ∫ f in disc n ρ, bump R f * G f ≤ R ^ 4 * ∫ f in disc n R, G f := by
  have c : Continuous fun f => bump R f * G f := by fun_prop
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (disc_compact ρ).measurableSet (disc_mono R0 hR) fun f hf => by rw [bump_out hf.2, zero_mul], ← integral_const_mul]
  exact integral_mono (c.continuousOn.integrableOn_compact (disc_compact R)) ((continuous_const.mul cG : Continuous fun f => R ^ 4 * G f).continuousOn.integrableOn_compact (disc_compact R)) fun f => mul_le_mul_of_nonneg_right (bump_up f) (G0 f)

/-! ### Part B. The energy in a ball -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {α β m C κ : ℝ} {B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W} {φ : (Fin (n + 1) → ℝ) → W} {φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- **The energy with the weight of a ball that gets smaller, from one size to another.** Nothing is asked of the state outside the ball. -/
theorem pass (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) {S : (Fin (n + 1) → ℝ) → W} (cS : Continuous S) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ (S q) q) {a₀ a ρ D : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (T : |a - a₀| ≤ ρ) (D0 : 0 ≤ D)
    (source : ∀ b ∈ Icc α β, |b - a₀| ≤ ρ → κ⁻¹ ^ 2 * ∫ f in disc n ρ, bump (ρ - |b - a₀|) f * ‖S (join b f)‖ ^ 2 ≤ D) :
    ∫ f in disc n ρ, bump (ρ - |a - a₀|) f * dens κ B φ φ₁ (join a f) ≤ Real.exp ((C + 1) * (β - α)) * ((∫ f in disc n ρ, bump ρ f * dens κ B φ φ₁ (join a₀ f)) + D) := by
  obtain ⟨σ, hσ, hend, inside⟩ := way h₀ ha
  have ss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have s' : ∀ s, ρ - σ * (a₀ + σ * s - a₀) = ρ - s := fun s => by linear_combination (-s) * ss
  have val : ∀ s f, cone (0 : Fin n → ℝ) a₀ σ ρ (join (a₀ + σ * s) f) = bump (ρ - s) f := fun s f => by simp only [cone, bump, join_zero, join_succ, s', Pi.zero_apply, sub_zero]
  have val₀ : ∀ f, cone (0 : Fin n → ℝ) a₀ σ ρ (join a₀ f) = bump ρ f := fun f => by simpa using val 0 f
  have val₁ : ∀ f, cone (0 : Fin n → ℝ) a₀ σ ρ (join a f) = bump (ρ - |a - a₀|) f := fun f => by simpa only [hend] using val |a - a₀| f
  have len : ∀ s ∈ Icc 0 |a - a₀|, |a₀ + σ * s - a₀| = s := fun s hs => by rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hs.1]
  have le := passes F κ0 t cS (cone_cut 0 a₀ σ ρ) (disc_compact ρ) h (abs_nonneg (a - a₀)) D0 hσ inside (fun s hs f hf => Or.inl (by
      rw [val]
      exact bump_out fun hr => hf (disc_mono (by linarith [hs.2]) (by linarith [hs.1]) hr)) ) (fun s _ f => by rw [val]; exact bump_pos _ _) (fun s hs f => by
      simp only [cone₁, Fin.cases_zero, join_zero, join_succ, s']
      have := mul_nonneg (le_max_right ((ρ - s) ^ 2 - ∑ x : Fin n, (f x - (0 : Fin n → ℝ) x) ^ 2) 0) (show 0 ≤ ρ - s by linarith [hs.2])
      nlinarith [this, ss]) (fun s hs f => by
      simp only [cone₁, Fin.cases_zero, Fin.cases_succ, join_zero, join_succ, s', mul_pow, neg_sq, ← Finset.mul_sum]
      rw [show σ ^ 2 = 1 by rw [sq, ss]]
      rcases le_total ((ρ - s) ^ 2 - ∑ x : Fin n, (f x - (0 : Fin n → ℝ) x) ^ 2) 0 with u | u
      · rw [max_eq_right u]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith) (fun s hs => by
      have := source _ (inside s hs) (by rw [len s hs]; linarith [hs.2])
      simpa only [val, len s hs] using this)
  rw [hend] at le
  simp only [val₀, val₁] at le
  have E0 : 0 ≤ ∫ f in disc n ρ, bump ρ f * dens κ B φ φ₁ (join a₀ f) := integral_nonneg fun f => mul_nonneg (bump_pos _ _) (dens_low F φ φ₁ h₀)
  refine le.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith [F.grow]))) (by positivity))
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.2, h₀.1], by linarith [ha.1, h₀.2]⟩

/-- **The energy in a ball at one size is bounded by the energy in a larger ball at another size.** The radius grows by the difference of the sizes and a margin `g`. -/
theorem nearby (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) {a₀ a s g ρ : ℝ} (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) (s0 : 0 ≤ s) (g0 : 0 ≤ g) (le : s + |a - a₀| + g ≤ ρ) :
    g ^ 4 * ∫ f in disc n s, dens κ B φ φ₁ (join a f) ≤ Real.exp ((C + 1) * (β - α)) * (ρ ^ 4 * ∫ f in disc n ρ, dens κ B φ φ₁ (join a₀ f)) := by
  have T0 := abs_nonneg (a - a₀)
  have cd := dens_cont (κ := κ) F.cont t.cont t.cont₁
  have p := pass F κ0 t (S := fun _ => 0) continuous_const h h₀ ha (ρ := ρ) (by linarith) le_rfl (by simp)
  rw [add_zero] at p
  refine ((low_sum s0 g0 (by linarith) (by linarith) (by fun_prop) fun f => dens_low F φ φ₁ ha).trans p).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact up_sum (by linarith) le_rfl (by fun_prop) fun f => dens_low F φ φ₁ h₀

/-- What the source of a quotient of differences brings, at one size. -/
theorem source_le (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) (x : Fin n) {a₀ b ρ M R₁ : ℝ} (lip : ∀ a ∈ Icc α β, ∀ f ∈ disc n ρ, ∀ h : ℝ, |h| ≤ 1 → ‖B (join a f + h • along x.succ) - B (join a f)‖ ≤ M * |h|)
    (big : ρ + 1 ≤ R₁) (h₀ : a₀ ∈ Icc α β) (hb : b ∈ Icc α β) (T : |b - a₀| ≤ ρ) {h' : ℝ} (p : 0 < h') (l : h' ≤ 1 / 2) :
    κ⁻¹ ^ 2 * ∫ f in disc n ρ, bump (ρ - |b - a₀|) f * ‖(κ * h'⁻¹) • (B (join b f + h' • along x.succ) - B (join b f)) (φ (join b f + h' • along x.succ))‖ ^ 2
      ≤ ρ ^ 4 * (M ^ 2 * (m⁻¹ * (16 * (Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f)))))) := by
  have cφ := t.cont
  have cB := F.cont
  have low := F.low
  have T0 := abs_nonneg (b - a₀)
  obtain ⟨R, hR⟩ : ∃ R, R = ρ - |b - a₀| := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; linarith
  have Rρ : R ≤ ρ := by rw [hR]; linarith
  rw [← hR]
  have I : ∀ {r : ℝ} {g : (Fin n → ℝ) → ℝ}, Continuous g → IntegrableOn g (disc n r) := fun cg => cg.continuousOn.integrableOn_compact (disc_compact _)
  have ab : |h'| = h' := abs_of_pos p
  have pt : ∀ f ∈ disc n R, ‖(κ * h'⁻¹) • (B (join b f + h' • along x.succ) - B (join b f)) (φ (join b f + h' • along x.succ))‖ ^ 2 ≤ κ ^ 2 * M ^ 2 * ‖φ (join b (f + h' • along x))‖ ^ 2 := fun f hf => by
    have l1 := lip b hb f (disc_mono R0 Rρ hf) h' (by rw [ab]; linarith)
    rw [ab] at l1
    have l2 := ((B (join b f + h' • along x.succ) - B (join b f)).le_opNorm (φ (join b f + h' • along x.succ))).trans (mul_le_mul_of_nonneg_right l1 (norm_nonneg _))
    rw [← join_place, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < κ * h'⁻¹), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left l2 (by positivity)).trans_eq ?_) 2
    field_simp
  have s0 := up_sum R0 Rρ (G := fun f => ‖(κ * h'⁻¹) • (B (join b f + h' • along x.succ) - B (join b f)) (φ (join b f + h' • along x.succ))‖ ^ 2) (by fun_prop) fun f => sq_nonneg _
  have s1 := setIntegral_mono_on (I (by fun_prop)) (I (by fun_prop)) (disc_compact (n := n) R).measurableSet pt
  rw [integral_const_mul] at s1
  have s2 := disc_shift (h := h') R0 x (G := fun f => ‖φ (join b f)‖ ^ 2) (by fun_prop) fun f => sq_nonneg _
  have s3 : ∫ f in disc n (R + |h'|), ‖φ (join b f)‖ ^ 2 ≤ ∫ f in disc n (R + 1 / 2), ‖φ (join b f)‖ ^ 2 :=
    setIntegral_mono_set (I (by fun_prop)) (Filter.Eventually.of_forall fun f => sq_nonneg _) (disc_mono (by positivity) (by rw [ab]; linarith)).eventuallyLE
  have cE : Continuous fun f => dens κ B φ φ₁ (join b f) := (dens_cont cB cφ t.cont₁).comp (by fun_prop)
  have s4 : ∫ f in disc n (R + 1 / 2), ‖φ (join b f)‖ ^ 2 ≤ m⁻¹ * ∫ f in disc n (R + 1 / 2), dens κ B φ φ₁ (join b f) := by
    rw [← integral_const_mul]
    exact integral_mono (I (by fun_prop)) ((I cE).const_mul _) fun f => weight_le F κ φ₁ (q := join b f) hb
  have s5 := nearby F κ0 t h h₀ hb (s := R + 1 / 2) (g := 1 / 2) (ρ := R₁) (by positivity) (by norm_num) (by rw [hR]; linarith)
  have s6 : ∫ f in disc n (R + 1 / 2), dens κ B φ φ₁ (join b f) ≤ 16 * (Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f))) := by linarith
  have e0 := ((s2.trans s3).trans s4).trans (mul_le_mul_of_nonneg_left s6 (inv_pos.mpr low).le)
  have n0 : 0 ≤ ∫ f in disc n R, ‖φ (join b (f + h' • along x))‖ ^ 2 := integral_nonneg fun f => sq_nonneg _
  have R4 : R ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ R0 Rρ 4
  calc κ⁻¹ ^ 2 * _ ≤ κ⁻¹ ^ 2 * (R ^ 4 * (κ ^ 2 * M ^ 2 * ∫ f in disc n R, ‖φ (join b (f + h' • along x))‖ ^ 2)) := mul_le_mul_of_nonneg_left (s0.trans (mul_le_mul_of_nonneg_left s1 (by positivity))) (by positivity)
    _ = R ^ 4 * (M ^ 2 * ∫ f in disc n R, ‖φ (join b (f + h' • along x))‖ ^ 2) := by field_simp
    _ ≤ ρ ^ 4 * (M ^ 2 * ∫ f in disc n R, ‖φ (join b (f + h' • along x))‖ ^ 2) := mul_le_mul_of_nonneg_right R4 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e0 (sq_nonneg M)) (by positivity)

/-- The sum of the energy of the means with a weight is continuous in the length. -/
theorem mean_sum (F : Firm α β m C B B₀) (t : Twice φ φ₁ φ₂) (x : Fin n) (R ρ b : ℝ) : Continuous fun h' : ℝ => ∫ f in disc n ρ, bump R f * dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join b f) := by
  refine continuous_parametric_integral_of_continuous (f := fun h' f => bump R f * dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join b f)) ?_ (disc_compact ρ)
  have j : Continuous fun p : ℝ × (Fin n → ℝ) => (p.1, join b p.2) := by fun_prop
  have j2 : Continuous fun p : ℝ × (Fin n → ℝ) => join b p.2 := by fun_prop
  have m1 := (mean_cont (e := along x.succ) (t.cont₁ x.succ)).comp j
  have m2 := fun i => (mean_cont (e := along x.succ) (t.cont₂ i x.succ)).comp j
  exact ((bump_cont R).comp continuous_snd).mul ((continuous_const.mul (continuous_finset_sum _ fun i _ => (((m2 i).const_smul κ).norm.pow 2))).add ((m1.const_smul κ).inner ((F.cont.comp j2).clm_apply (m1.const_smul κ))))

/-- **The energy of the slopes along the field in a ball,** by what is in a larger ball at another size. The bound does not depend on `κ`. -/
theorem slopes_near [CompleteSpace W] (F : Firm α β m C B B₀) (κ0 : 0 < κ) (t : Twice φ φ₁ φ₂) (h : ∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) (x : Fin n) {a₀ a s ρ M R₁ : ℝ} (lip : ∀ a ∈ Icc α β, ∀ f ∈ disc n ρ, ∀ h : ℝ, |h| ≤ 1 → ‖B (join a f + h • along x.succ) - B (join a f)‖ ≤ M * |h|)
    (s0 : 0 ≤ s) (le : s + |a - a₀| + 1 ≤ ρ) (big : ρ + 1 ≤ R₁) (h₀ : a₀ ∈ Icc α β) (ha : a ∈ Icc α β) :
    ∫ f in disc n s, second κ B φ₁ φ₂ x (join a f) ≤ Real.exp ((C + 1) * (β - α)) * (ρ ^ 4 * (∫ f in disc n ρ, second κ B φ₁ φ₂ x (join a₀ f))
      + ρ ^ 4 * (M ^ 2 * (m⁻¹ * (16 * (Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f))))))) := by
  have T0 := abs_nonneg (a - a₀)
  have cφ := t.cont
  have cB := F.cont
  have low := F.low
  have E1 : 0 ≤ ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f) := integral_nonneg fun f => dens_low F φ φ₁ h₀
  have c2 := second_cont (κ := κ) F t x
  have pos : ∀ b ∈ Icc α β, ∀ f, 0 ≤ second κ B φ₁ φ₂ x (join b f) := fun b hb f => dens_low F _ _ (q := join b f) hb
  have main : ∀ h' : ℝ, 0 < h' → h' ≤ 1 / 2 → ∫ f in disc n ρ, bump (ρ - |a - a₀|) f * dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join a f)
      ≤ Real.exp ((C + 1) * (β - α)) * ((∫ f in disc n ρ, bump ρ f * dens κ B (fun q => κ • mean (along x.succ) (φ₁ x.succ) h' q) (fun i q => κ • mean (along x.succ) (φ₂ i x.succ) h' q) (join a₀ f)) + ρ ^ 4 * (M ^ 2 * (m⁻¹ * (16 * (Real.exp ((C + 1) * (β - α)) * (R₁ ^ 4 * ∫ f in disc n R₁, dens κ B φ φ₁ (join a₀ f))))))) := fun h' p l => by
    have e1 := fun q => mean_is (t.cont₁ x.succ) (t.slope x.succ) p.ne' q
    have e2 := fun i q => mean_is (t.cont₂ i x.succ) (t.slope₁ i x.succ) p.ne' q
    simp only [e1, e2, smul_smul]
    exact pass F κ0 (quotient t (κ * h'⁻¹) (h' • along x.succ)) (S := fun q => (κ * h'⁻¹) • (B (q + h' • along x.succ) - B q) (φ (q + h' • along x.succ))) (by fun_prop) (fun q hq => quotient_holds (h q hq) (h _ (by rwa [same_size]))) h₀ ha (by linarith) (by positivity)
      fun b hb T => source_le F κ0 t h x lip big h₀ hb T p l
  have lim := fun R b => ((mean_sum (κ := κ) F t x R ρ b).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [mean_zero] at lim
  have fin := le_of_tendsto_of_tendsto (lim (ρ - |a - a₀|) a) (((lim ρ a₀).add_const _).const_mul _) (by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h' hh
    exact main h' hh.1 hh.2)
  have lo := low_sum s0 zero_le_one (R := ρ - |a - a₀|) (ρ := ρ) (by linarith) (by linarith) (G := fun f => second κ B φ₁ φ₂ x (join a f)) (by fun_prop) (pos a ha)
  rw [one_pow, one_mul] at lo
  refine (lo.trans fin).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Real.exp_pos _).le)
  exact up_sum (by linarith) le_rfl (G := fun f => second κ B φ₁ φ₂ x (join a₀ f)) (by fun_prop) (pos a₀ h₀)
end

#print axioms disc_each
#print axioms disc_sub
#print axioms disc_mono
#print axioms disc_compact
#print axioms box_disc
#print axioms disc_step
#print axioms disc_shift
#print axioms bump_cont
#print axioms bump_pos
#print axioms bump_out
#print axioms bump_up
#print axioms bump_low
#print axioms low_sum
#print axioms up_sum
#print axioms pass
#print axioms nearby
#print axioms source_le
#print axioms mean_sum
#print axioms slopes_near

end Fieldlocal
