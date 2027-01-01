import Followed
import Tuning

/- **A quantum theory for any law of finitely many waves.** The waves have heights `ψ` and speeds `p` at finitely many places. Their law is Hamilton's law with any smooth bounded energy `F`. Let a motion be given that solves this law nearly, and let the energy norm of the distance between another motion and this one grow at most at some rate. Then the file gives a quantum theory whose energy is the operator of `F`, and a state for which every observable stays as close to its classical value as one likes at all times, if the scale is large. The scale is the ratio of the size of the waves to the size of the quantum effects. -/
namespace Escort
open MeasureTheory Filter Topology Fading Portrait Answers Marked Joined Followed Tuning
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The modes from the file on normal modes, as one thing. -/
structure Key (a : ι → ℝ) (Q : Matrix ι ι ℝ) where
  ω : ι → ℝ
  X : ι → ι → ℝ
  Y : ι → ι → ℝ
  pos : ∀ k, 0 < ω k
  turn : ∀ i j, ∑ k, X j k * Y i k = if i = j then -(a j)⁻¹ else 0
  heights : ∀ x y : ι → ℝ, ∑ i, ∑ j, Q i j * (∑ k, X i k * x k) * (∑ k, X j k * y k) = ∑ k, ω k * (x k * y k)
  speeds : ∀ x y : ι → ℝ, ∑ i, a i * ((∑ k, Y i k * x k) * (∑ k, Y i k * y k)) = ∑ k, ω k * (x k * y k)

theorem key {a : ι → ℝ} (a0 : ∀ i, 0 < a i) {Q : Matrix ι ι ℝ} (sym : ∀ i j, Q i j = Q j i) (big : ∀ x : ι → ℝ, ∑ i, a i * x i ^ 2 ≤ ∑ i, ∑ j, Q i j * x i * x j) : Nonempty (Key a Q) := by
  obtain ⟨ω, X, Y, h1, h2, h3, h4⟩ := modes a0 sym big
  exact ⟨⟨ω, X, Y, h1, h2, h3, h4⟩⟩

variable {a : ι → ℝ} {Q : Matrix ι ι ℝ} (K : Key a Q)

/-- The heights of the waves for the numbers `z` of the modes, at the scale `s`. -/
noncomputable def high (s : ℝ) (z : ι → ℂ) (i : ι) : ℝ := ∑ k, K.X i k * ((z k).re / s)

/-- The speeds of the waves. -/
noncomputable def fast (s : ℝ) (z : ι → ℂ) (i : ι) : ℝ := ∑ k, K.Y i k * ((z k).im / s)

omit [Fintype ι] [DecidableEq ι] in
/-- An observable of the waves: continuous and bounded. -/
def Calm (r : (ι → ℝ) → (ι → ℝ) → ℝ) : Prop := (Continuous fun x : (ι → ℝ) × (ι → ℝ) => r x.1 x.2) ∧ ∃ C, ∀ ψ p, |r ψ p| ≤ C

theorem high_flows (s : ℝ) : Continuous (high K s) := continuous_pi fun i => by unfold high; fun_prop

theorem fast_flows (s : ℝ) : Continuous (fast K s) := continuous_pi fun i => by unfold fast; fun_prop

variable {r : (ι → ℝ) → (ι → ℝ) → ℝ}

theorem Calm.mild (hr : Calm r) (s : ℝ) : Mild fun z => (r (high K s z) (fast K s z) : ℂ) := by
  obtain ⟨c, C, hC⟩ := hr
  refine ⟨Complex.continuous_ofReal.comp (c.comp ((high_flows K s).prodMk (fast_flows K s))), C, fun z => ?_⟩
  rw [Complex.norm_real]
  exact hC _ _

/-- **The operator of an observable**, at the scale `s`. -/
noncomputable def shown (s : ℝ) (r : (ι → ℝ) → (ι → ℝ) → ℝ) (hr : Calm r) : State ι →L[ℂ] State ι := seen _ (hr.mild K s)

theorem shown_self (s : ℝ) (hr : Calm r) : IsSelfAdjoint (shown K s r hr) := seen_self _ fun _ => Complex.conj_ofReal _

omit [DecidableEq ι] in
theorem scaled {A : State ι →L[ℂ] State ι} (h : IsSelfAdjoint A) (s : ℝ) : IsSelfAdjoint (((s : ℝ) : ℂ) • A) := by
  rw [IsSelfAdjoint, star_smul, h.star_eq]
  congr 1
  exact Complex.conj_ofReal _

/-- A law: an energy `F` with its derivatives `A` for the heights and `B` for the speeds. -/
structure Force (F : (ι → ℝ) → (ι → ℝ) → ℝ) (A B : (ι → ℝ) → (ι → ℝ) → ι → ℝ) : Prop where
  calm : Calm F
  up : ∀ i, Calm fun ψ p => A ψ p i
  along : ∀ i, Calm fun ψ p => B ψ p i
  moves : ∀ ψ p ξ η : ι → ℝ, HasDerivAt (fun h : ℝ => F (ψ + h • ξ) (p + h • η)) (∑ i, A ψ p i * ξ i + ∑ i, B ψ p i * η i) 0

/-- **The quantum motion.** Its energy is the operator of `F`, times the square of the scale. -/
noncomputable def ride {F : (ι → ℝ) → (ι → ℝ) → ℝ} (hF : Calm F) (s : ℝ) : Motion (State ι) := driven (((s ^ 2 : ℝ) : ℂ) • shown K s F hF) (scaled (shown_self K s hF) _)

/-- The energy norm. -/
def gap (a : ι → ℝ) (Q : Matrix ι ι ℝ) (ξ η : ι → ℝ) : ℝ := ∑ i, ∑ j, Q i j * ξ i * ξ j + ∑ i, a i * η i ^ 2

omit [DecidableEq ι] in
theorem seen_scale {G : (ι → ℂ) → ℂ} (hG : Mild G) (c : ℂ) (hc : Mild fun z => c * G z) : seen (fun z => c * G z) hc = c • seen G hG := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [seen_inner, ContinuousLinearMap.smul_apply, inner_smul_right, seen_inner, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- The numbers of the modes for given heights and speeds. -/
noncomputable def modesOf (ψ p : ι → ℝ) (k : ι) : ℂ := ⟨-∑ i, K.Y i k * (a i * ψ i), -∑ i, K.X i k * (a i * p i)⟩

include K in
theorem back_high (a0 : ∀ i, 0 < a i) (ψ : ι → ℝ) (j : ι) : ∑ k, K.X j k * (-∑ i, K.Y i k * (a i * ψ i)) = ψ j := by
  have e : ∀ k, K.X j k * (-∑ i, K.Y i k * (a i * ψ i)) = ∑ i, -(a i * ψ i) * (K.X j k * K.Y i k) := fun k => by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, K.turn, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have := (a0 j).ne'
  field_simp

include K in
theorem back_fast (a0 : ∀ i, 0 < a i) (p : ι → ℝ) (j : ι) : ∑ k, K.Y j k * (-∑ i, K.X i k * (a i * p i)) = p j := by
  have e : ∀ k, K.Y j k * (-∑ i, K.X i k * (a i * p i)) = ∑ i, -(a i * p i) * (K.X i k * K.Y j k) := fun k => by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, K.turn, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have := (a0 j).ne'
  field_simp

variable {F : (ι → ℝ) → (ι → ℝ) → ℝ} {A B : (ι → ℝ) → (ι → ℝ) → ι → ℝ}

/-- The energy as a function of the modes, with its derivatives. -/
theorem force_slopes (f : Force F A B) {s : ℝ} (s0 : 0 < s) : Slopes (fun z => ((s ^ 2 : ℝ) : ℂ) * (F (high K s z) (fast K s z) : ℂ))
    fun k z => (s * ((∑ i, A (high K s z) (fast K s z) i * K.X i k : ℝ) + Complex.I * (∑ i, B (high K s z) (fast K s z) i * K.Y i k : ℝ))) / 2 := fun k => by
  have cA : Continuous fun z => ((s * ∑ i, A (high K s z) (fast K s z) i * K.X i k : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_finset_sum _ fun i _ => ((f.up i).1.comp ((high_flows K s).prodMk (fast_flows K s))).mul continuous_const))
  have cB : Continuous fun z => ((s * ∑ i, B (high K s z) (fast K s z) i * K.Y i k : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_finset_sum _ fun i _ => ((f.along i).1.comp ((high_flows K s).prodMk (fast_flows K s))).mul continuous_const))
  choose a' ha using fun i => (f.up i).2
  choose b' hb using fun i => (f.along i).2
  refine ⟨_, _, cA, cB, ⟨s * ∑ i, a' i * |K.X i k| + s * ∑ i, b' i * |K.Y i k|, fun z => ?_⟩, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have a'0 : ∀ i, 0 ≤ a' i := fun i => (abs_nonneg _).trans (ha i 0 0)
    have b'0 : ∀ i, 0 ≤ b' i := fun i => (abs_nonneg _).trans (hb i 0 0)
    have h1 : 0 ≤ s * ∑ i, a' i * |K.X i k| := mul_nonneg s0.le (Finset.sum_nonneg fun i _ => mul_nonneg (a'0 i) (abs_nonneg _))
    have h2 : 0 ≤ s * ∑ i, b' i * |K.Y i k| := mul_nonneg s0.le (Finset.sum_nonneg fun i _ => mul_nonneg (b'0 i) (abs_nonneg _))
    constructor
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos s0]
      refine le_trans (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) s0.le) (le_add_of_nonneg_right h2)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha i _ _) (abs_nonneg _)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos s0]
      refine le_trans (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) s0.le) (le_add_of_nonneg_left h1)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb i _ _) (abs_nonneg _)
  · have e1 : ∀ h : ℝ, high K s (z + h • step k) = high K s z + h • fun i => K.X i k / s := fun h => funext fun i => by
      show ∑ m, K.X i m * (((z + h • step k) m).re / s) = ∑ m, K.X i m * ((z m).re / s) + h * (K.X i k / s)
      have q : ∀ m, K.X i m * (((z + h • step k) m).re / s) = K.X i m * ((z m).re / s) + if m = k then h * (K.X i m / s) else 0 := fun m => by
        simp only [step, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
        split_ifs <;> simp
        ring
      simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e2 : ∀ h : ℝ, fast K s (z + h • step k) = fast K s z + h • (0 : ι → ℝ) := fun h => funext fun i => by
      rw [smul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [step, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    have d := ((f.moves (high K s z) (fast K s z) (fun i => K.X i k / s) 0).const_mul (s ^ 2)).ofReal_comp
    simp only [← e1, ← e2, Complex.ofReal_mul (s ^ 2)] at d
    refine d.congr_deriv ?_
    rw [← Complex.ofReal_mul]
    refine congrArg _ ?_
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := s0.ne'
    field_simp
  · have e1 : ∀ h : ℝ, fast K s (z + h • side k) = fast K s z + h • fun i => K.Y i k / s := fun h => funext fun i => by
      show ∑ m, K.Y i m * (((z + h • side k) m).im / s) = ∑ m, K.Y i m * ((z m).im / s) + h * (K.Y i k / s)
      have q : ∀ m, K.Y i m * (((z + h • side k) m).im / s) = K.Y i m * ((z m).im / s) + if m = k then h * (K.Y i m / s) else 0 := fun m => by
        simp only [side, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
        split_ifs <;> simp
        ring
      simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e2 : ∀ h : ℝ, high K s (z + h • side k) = high K s z + h • (0 : ι → ℝ) := fun h => funext fun i => by
      rw [smul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [side, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    have d := ((f.moves (high K s z) (fast K s z) 0 (fun i => K.Y i k / s)).const_mul (s ^ 2)).ofReal_comp
    simp only [← e1, ← e2, Complex.ofReal_mul (s ^ 2)] at d
    refine d.congr_deriv ?_
    rw [← Complex.ofReal_mul]
    refine congrArg _ ?_
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := s0.ne'
    field_simp
  · push_cast
    ring

/-- **Quantum waves follow the classical motion.** `ψ₀` and `p₀` are the given motion, `ψ₁` and `p₁` are its velocities. The condition `le` says that all classical motions leave the given one at most at the rate `C`, up to `δ`. -/
theorem escorted (a0 : ∀ i, 0 < a i) (f : Force F A B) {ψ₀ p₀ ψ₁ p₁ : ℝ → ι → ℝ} (dψ : ∀ i t, HasDerivAt (fun t => ψ₀ t i) (ψ₁ t i) t) (dp : ∀ i t, HasDerivAt (fun t => p₀ t i) (p₁ t i) t)
    {C δ Z : ℝ} (C0 : 0 ≤ C) (δ0 : 0 ≤ δ) (le : ∀ t, 0 ≤ t → t ≤ Z → ∀ ψ p : ι → ℝ, 2 * (∑ i, ∑ j, Q i j * (ψ i - ψ₀ t i) * (B ψ p j / (2 * a j) - ψ₁ t j) + ∑ i, a i * ((p i - p₀ t i) * (-(A ψ p i / (2 * a i)) - p₁ t i))) ≤ C * gap a Q (ψ - ψ₀ t) (p - p₀ t) + δ)
    {s : ℝ} (s0 : 0 < s) : ∃ x : State ι, ‖x‖ = 1 ∧ ∀ t, 0 ≤ t → t ≤ Z → ∀ (r : (ι → ℝ) → (ι → ℝ) → ℝ) (hr : Calm r) (r₀ L δ' : ℝ), 0 ≤ L → (∀ ψ p, (r ψ p - r₀) ^ 2 ≤ L * gap a Q (ψ - ψ₀ t) (p - p₀ t) + δ') →
      ‖shown K s r hr ((ride K f.calm s).go t x) - (r₀ : ℂ) • (ride K f.calm s).go t x‖ ^ 2 ≤ L * (Real.exp (C * t) * ((∑ k, K.ω k) * spread ι / s ^ 2 + δ * t)) + δ' := by
  have s1 := s0.ne'
  set G : (ι → ℂ) → ℂ := fun z => ((s ^ 2 : ℝ) : ℂ) * (F (high K s z) (fast K s z) : ℂ)
  have hG : Mild G := by
    obtain ⟨c, C, hC⟩ := f.calm.mild K s
    refine ⟨continuous_const.mul c, s ^ 2 * C, fun z => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left (hC z) (sq_nonneg s)
  have real : ∀ z, conj (G z) = G z := fun z => by rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  have sl := force_slopes K f s0
  -- the path in the numbers of the modes
  let b : ℝ → ι → ℂ := fun t k => s * modesOf K (ψ₀ t) (p₀ t) k
  let b' : ℝ → ι → ℂ := fun t k => s * modesOf K (ψ₁ t) (p₁ t) k
  have mk : ∀ ψ p k, modesOf K ψ p k = ((-∑ i, K.Y i k * (a i * ψ i) : ℝ) : ℂ) + ((-∑ i, K.X i k * (a i * p i) : ℝ) : ℂ) * Complex.I := fun ψ p k => Complex.mk_eq_add_mul_I _ _
  have db : ∀ k t, HasDerivAt (fun t => b t k) (b' t k) t := fun k t => by
    have h1 : HasDerivAt (fun t => -∑ i, K.Y i k * (a i * ψ₀ t i)) (-∑ i, K.Y i k * (a i * ψ₁ t i)) t := (HasDerivAt.fun_sum fun i _ => ((dψ i t).const_mul (a i)).const_mul (K.Y i k)).fun_neg
    have h2 : HasDerivAt (fun t => -∑ i, K.X i k * (a i * p₀ t i)) (-∑ i, K.X i k * (a i * p₁ t i)) t := (HasDerivAt.fun_sum fun i _ => ((dp i t).const_mul (a i)).const_mul (K.X i k)).fun_neg
    have h := (h1.ofReal_comp.fun_add (h2.ofReal_comp.mul_const Complex.I)).const_mul (s : ℂ)
    simp only [b, b', mk]
    exact h
  -- the two parts of the distance
  have hξ : ∀ t z i, ∑ k, K.X i k * ((z k - b t k).re / s) = high K s z i - ψ₀ t i := fun t z i => by
    rw [← back_high K a0 (ψ₀ t) i, high, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (b t k).re = s * (-∑ i, K.Y i k * (a i * ψ₀ t i)) := Complex.re_ofReal_mul _ _
    rw [Complex.sub_re, this]
    field_simp
  have hη : ∀ t z i, ∑ k, K.Y i k * ((z k - b t k).im / s) = fast K s z i - p₀ t i := fun t z i => by
    rw [← back_fast K a0 (p₀ t) i, fast, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (b t k).im = s * (-∑ i, K.X i k * (a i * p₀ t i)) := Complex.im_ofReal_mul _ _
    rw [Complex.sub_im, this]
    field_simp
  have dist : ∀ t z, ∑ k, K.ω k * ‖z k - b t k‖ ^ 2 = s ^ 2 * gap a Q (high K s z - ψ₀ t) (fast K s z - p₀ t) := fun t z => by
    have h1 := K.heights (fun k => (z k - b t k).re / s) fun k => (z k - b t k).re / s
    have h2 := K.speeds (fun k => (z k - b t k).im / s) fun k => (z k - b t k).im / s
    simp only [hξ] at h1
    simp only [hη] at h2
    have h3 : gap a Q (high K s z - ψ₀ t) (fast K s z - p₀ t) = ∑ k, K.ω k * ((z k - b t k).re / s * ((z k - b t k).re / s)) + ∑ k, K.ω k * ((z k - b t k).im / s * ((z k - b t k).im / s)) := by
      rw [← h1, ← h2, gap]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [h3, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    field_simp
  -- the velocities
  have go : ∀ t z, ∑ k, K.ω k * (2 * (conj (z k - b t k) * (Complex.I * ((s * ((∑ i, A (high K s z) (fast K s z) i * K.X i k : ℝ) + Complex.I * (∑ i, B (high K s z) (fast K s z) i * K.Y i k : ℝ))) / 2) - b' t k)).re)
      = s ^ 2 * (2 * (∑ i, ∑ j, Q i j * (high K s z i - ψ₀ t i) * (B (high K s z) (fast K s z) j / (2 * a j) - ψ₁ t j) + ∑ i, a i * ((fast K s z i - p₀ t i) * (-(A (high K s z) (fast K s z) i / (2 * a i)) - p₁ t i)))) := fun t z => by
    set A' := A (high K s z) (fast K s z)
    set B' := B (high K s z) (fast K s z)
    let α : ι → ℝ := fun k => -(∑ i, B' i * K.Y i k) / 2 + ∑ i, K.Y i k * (a i * ψ₁ t i)
    let β : ι → ℝ := fun k => (∑ i, A' i * K.X i k) / 2 + ∑ i, K.X i k * (a i * p₁ t i)
    have hα : ∀ j, ∑ k, K.X j k * α k = B' j / (2 * a j) - ψ₁ t j := fun j => by
      have h1 := back_high K a0 (fun i => B' i / (2 * a i) - ψ₁ t i) j
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
      show -(∑ i, B' i * K.Y i k) / 2 + ∑ i, K.Y i k * (a i * ψ₁ t i) = _
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (a0 i).ne'
      field_simp
      ring
    have hβ : ∀ j, ∑ k, K.Y j k * β k = -(A' j / (2 * a j)) - p₁ t j := fun j => by
      have h1 := back_fast K a0 (fun i => -(A' i / (2 * a i)) - p₁ t i) j
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
      show (∑ i, A' i * K.X i k) / 2 + ∑ i, K.X i k * (a i * p₁ t i) = _
      rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (a0 i).ne'
      field_simp
      ring
    have h1 := K.heights (fun k => (z k - b t k).re / s) α
    have h2 := K.speeds (fun k => (z k - b t k).im / s) β
    simp only [hξ, hα] at h1
    simp only [hη, hβ] at h2
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have r1 : (b' t k).re = s * (-∑ i, K.Y i k * (a i * ψ₁ t i)) := Complex.re_ofReal_mul _ _
    have r2 : (b' t k).im = s * (-∑ i, K.X i k * (a i * p₁ t i)) := Complex.im_ofReal_mul _ _
    have r3 : ∀ x y : ℝ, (Complex.I * ((s * ((x : ℂ) + Complex.I * (y : ℂ))) / 2)) = ((-(s * y / 2) : ℝ) : ℂ) + ((s * x / 2 : ℝ) : ℂ) * Complex.I := fun x y => by
      push_cast
      linear_combination (s * y / 2 : ℂ) * Complex.I_sq
    rw [r3, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re (_ + _), Complex.sub_im (_ + _), r1, r2]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, α, β]
    field_simp
    ring
  have lee : ∀ t, 0 ≤ t → t ≤ Z → ∀ z : ι → ℂ, ∑ k, K.ω k * (2 * (conj (z k - b t k) * (Complex.I * ((s * ((∑ i, A (high K s z) (fast K s z) i * K.X i k : ℝ) + Complex.I * (∑ i, B (high K s z) (fast K s z) i * K.Y i k : ℝ))) / 2) - b' t k)).re) ≤ C * (∑ k, K.ω k * ‖z k - b t k‖ ^ 2) + s ^ 2 * δ := fun t t0 tZ z => by
    rw [go, dist]
    have := mul_le_mul_of_nonneg_left (le t t0 tZ (high K s z) (fast K s z)) (sq_nonneg s)
    linarith
  have same : ride K f.calm s = course hG real := by
    have e : ((s ^ 2 : ℝ) : ℂ) • shown K s F f.calm = seen G hG := (seen_scale (f.calm.mild K s) _ hG).symm
    unfold ride course
    congr 1
  refine ⟨point (b 0), ?_, fun t t0 tZ r hr r₀ L δ' L0 hL => ?_⟩
  · have o := own (point (b 0))
    have o' : ⟪point (b 0), point (b 0)⟫_ℂ = bell (b 0) (b 0) := drawn_drawn _ _
    have o'' : ‖bell (b 0) (b 0)‖ ^ 2 = 1 := by rw [bell_size, sub_self]; simp [square]
    rw [← o', o, Complex.norm_real, Real.norm_eq_abs, sq_abs] at o''
    have := (pow_eq_one_iff_of_nonneg (sq_nonneg _) two_ne_zero).mp o''
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  obtain ⟨i, h⟩ := followed hG sl real (fun k => (K.pos k).le) db C0 (mul_nonneg (sq_nonneg s) δ0) lee t0 tZ
  rw [same]
  set x := (course hG real).go t (point (b 0)) with hx
  have n1 : ∫ z, ‖look x z‖ ^ 2 ∂(area ι) = 1 := by
    rw [← state_norm, hx, (course hG real).go t |>.norm_map]
    have o := own (point (b 0))
    have o' : ⟪point (b 0), point (b 0)⟫_ℂ = bell (b 0) (b 0) := drawn_drawn _ _
    have o'' : ‖bell (b 0) (b 0)‖ ^ 2 = 1 := by rw [bell_size, sub_self]; simp [square]
    rw [← o', o, Complex.norm_real, Real.norm_eq_abs, sq_abs] at o''
    exact (pow_eq_one_iff_of_nonneg (sq_nonneg _) two_ne_zero).mp o''
  refine (seen_sharp _ (r₀ : ℂ) x).trans ?_
  have ii := i.const_mul (L / s ^ 2)
  have jj := (look_square x).const_mul δ'
  have pt : ∀ z, ‖(r (high K s z) (fast K s z) : ℂ) - r₀‖ ^ 2 * ‖look x z‖ ^ 2 ≤ L / s ^ 2 * ((∑ k, K.ω k * ‖z k - b t k‖ ^ 2) * ‖look x z‖ ^ 2) + δ' * ‖look x z‖ ^ 2 := fun z => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← add_mul, dist]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (hL _ _).trans_eq ?_
    field_simp
  have mm : Integrable (fun z => ‖(r (high K s z) (fast K s z) : ℂ) - r₀‖ ^ 2 * ‖look x z‖ ^ 2) (area ι) := by
    refine (ii.add jj).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((((hr.mild K s).1.sub continuous_const).norm.pow 2).mul ((look_flows x).norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pt z
  refine (integral_mono mm (ii.add jj) pt).trans ?_
  show ∫ z, (L / s ^ 2 * ((∑ k, K.ω k * ‖z k - b t k‖ ^ 2) * ‖look x z‖ ^ 2) + δ' * ‖look x z‖ ^ 2) ∂(area ι) ≤ _
  rw [integral_add ii jj, integral_const_mul, integral_const_mul, n1, mul_one]
  refine add_le_add_right ?_ _
  calc L / s ^ 2 * ∫ z, (∑ k, K.ω k * ‖z k - b t k‖ ^ 2) * ‖look x z‖ ^ 2 ∂(area ι) ≤ L / s ^ 2 * (Real.exp (C * t) * ((∑ k, K.ω k) * spread ι + s ^ 2 * δ * t)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

#print axioms key
#print axioms high_flows
#print axioms fast_flows
#print axioms Calm.mild
#print axioms shown_self
#print axioms scaled
#print axioms seen_scale
#print axioms back_high
#print axioms back_fast
#print axioms force_slopes
#print axioms escorted
end Escort
