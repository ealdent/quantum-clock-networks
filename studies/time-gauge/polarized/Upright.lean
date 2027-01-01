import Nearby
import Glide

/- **States with waves on one upright line.** The heights of the waves may be any functions, and the numbers in front stay bounded. Then lengths and overlaps stay bounded, and everything depends continuously on the heights. -/
namespace Upright
open Swaps Mirror Weave Entries Relations Conjugate Nearby Glide
open scoped ComplexConjugate InnerProductSpace
open Filter Topology

variable {X : Type*} [TopologicalSpace X] {ε : ℝ}

/-- Combinations of words with all points on the line `ε`, continuous and with bounded numbers in front. All points come from the family `Z`. -/
inductive Lined (ε : ℝ) (Z : Set (X → Right)) : (X → Acts) → Prop
  | bare : Lined ε Z fun _ => bare
  | put {z : X → Right} (mem : z ∈ Z) (hz : Continuous z) (re : ∀ t, (z t).1.re = ε) (c d : Bool) {s : X → Acts} : Lined ε Z s → Lined ε Z fun t => put ((z t, c), d) (s t)
  | zero : Lined ε Z fun _ => 0
  | add {r s : X → Acts} : Lined ε Z r → Lined ε Z s → Lined ε Z fun t => r t + s t
  | smul {k : X → ℂ} (hk : Continuous k) {C : ℝ} (b : ∀ t, ‖k t‖ ≤ C) {s : X → Acts} : Lined ε Z s → Lined ε Z fun t => k t • s t

variable {Z : Set (X → Right)}

theorem Lined.smooth {s : X → Acts} (h : Lined ε Z s) : Smooth s := by
  induction h with
  | bare => exact Smooth.bare
  | put _ hz _ c d _ ih => exact ih.put hz c d
  | zero => exact Smooth.zero
  | add _ _ h h' => exact h.add h'
  | smul hk _ _ h => exact h.smul hk

/-- Away from the poles the numbers in the rule are bounded. -/
theorem factor {r : ℝ} (r0 : 0 < r) {s : ℂ} (h : r ≤ ‖s - 1‖) (h' : r ≤ ‖s + 1‖) : s ^ 2 - 1 ≠ 0 ∧ ‖(s ^ 2 - 1)⁻¹‖ ≤ r⁻¹ * r⁻¹ ∧ ‖(s ^ 2 - 1)⁻¹ * s‖ ≤ r⁻¹ ∧ ‖(s ^ 2 - 1)⁻¹ * (s - 1)‖ ≤ r⁻¹ ∧ ‖(s ^ 2 - 1)⁻¹ * (s * (s - 1))‖ ≤ 1 + r⁻¹ := by
  have n1 : s - 1 ≠ 0 := norm_pos_iff.mp (r0.trans_le h)
  have n2 : s + 1 ≠ 0 := norm_pos_iff.mp (r0.trans_le h')
  have f : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  have i1 : ‖(s - 1)⁻¹‖ ≤ r⁻¹ := by rw [norm_inv]; exact inv_anti₀ r0 h
  have i2 : ‖(s + 1)⁻¹‖ ≤ r⁻¹ := by rw [norm_inv]; exact inv_anti₀ r0 h'
  refine ⟨by rw [f]; exact mul_ne_zero n1 n2, ?_, ?_, ?_, ?_⟩
  · rw [f, mul_inv, norm_mul]
    exact mul_le_mul i1 i2 (norm_nonneg _) (inv_nonneg.mpr r0.le)
  · have : (s ^ 2 - 1)⁻¹ * s = (1 / 2) * ((s - 1)⁻¹ + (s + 1)⁻¹) := by rw [f]; field_simp; ring
    rw [this, norm_mul]
    have := (norm_add_le (s - 1)⁻¹ (s + 1)⁻¹).trans (add_le_add i1 i2)
    norm_num
    linarith
  · have : (s ^ 2 - 1)⁻¹ * (s - 1) = (s + 1)⁻¹ := by rw [f]; field_simp
    rwa [this]
  · have : (s ^ 2 - 1)⁻¹ * (s * (s - 1)) = 1 - (s + 1)⁻¹ := by rw [f]; field_simp; ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith

/-- To take a wave away on the same line, or on the opposite one, does not lead out of these states. -/
theorem Lined.wipe (e : 1 / 2 < ε) {s : X → Acts} (h : Lined ε Z s) : ∀ (a b : Bool) {y : X → ℂ}, Continuous y → ((∀ t, (y t).re = ε) ∨ ∀ t, (y t).re = -ε) → Lined ε Z fun t => Entries.wipe a b (y t) (s t) := by
  induction h with
  | bare =>
    intro a b y _ _
    simp only [wipe_bare]
    split_ifs
    · exact Lined.bare
    · exact Lined.zero
  | @put z mem hz re c d s _ ih =>
    intro a b y hy line
    let σ : X → ℂ := fun t => y t + (z t).1
    have cs : Continuous σ := hy.add (continuous_subtype_val.comp hz)
    obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ t, r ≤ ‖σ t - 1‖ ∧ r ≤ ‖σ t + 1‖ := by
      rcases line with l | l
      · refine ⟨min 1 (2 * ε - 1), lt_min one_pos (by linarith), fun t => ?_⟩
        have e1 : (σ t).re = 2 * ε := by simp only [σ]; rw [Complex.add_re, l, re]; ring
        have a1 := Complex.abs_re_le_norm (σ t - 1)
        have a2 := Complex.abs_re_le_norm (σ t + 1)
        rw [Complex.sub_re, Complex.one_re, e1] at a1
        rw [Complex.add_re, Complex.one_re, e1] at a2
        exact ⟨((min_le_right _ _).trans (le_abs_self _)).trans a1, ((min_le_left _ _).trans ((by linarith : (1 : ℝ) ≤ 2 * ε + 1).trans (le_abs_self _))).trans a2⟩
      · refine ⟨1, one_pos, fun t => ?_⟩
        have e1 : (σ t).re = 0 := by simp only [σ]; rw [Complex.add_re, l, re]; ring
        have a1 := Complex.abs_re_le_norm (σ t - 1)
        have a2 := Complex.abs_re_le_norm (σ t + 1)
        rw [Complex.sub_re, Complex.one_re, e1] at a1
        rw [Complex.add_re, Complex.one_re, e1] at a2
        norm_num at a1 a2
        exact ⟨a1, a2⟩
    have F := fun t => factor r0 (hr t).1 (hr t).2
    have c0 : Continuous fun t => (σ t ^ 2 - 1)⁻¹ := ((cs.pow 2).sub continuous_const).inv₀ fun t => (F t).1
    have P : ∀ a' b' c' d', Lined ε Z fun t => Swaps.put ((z t, c'), d') (Entries.wipe a' b' (y t) (s t)) := fun a' b' c' d' => (ih a' b' hy line).put mem hz re c' d'
    have k0 : ∀ a' b' c' d', Lined ε Z fun t => (σ t ^ 2 - 1)⁻¹ • Swaps.put ((z t, c'), d') (Entries.wipe a' b' (y t) (s t)) := fun a' b' c' d' => (P a' b' c' d').smul c0 fun t => (F t).2.1
    have k1 : ∀ a' b' c' d', Lined ε Z fun t => ((σ t ^ 2 - 1)⁻¹ * σ t) • Swaps.put ((z t, c'), d') (Entries.wipe a' b' (y t) (s t)) := fun a' b' c' d' => (P a' b' c' d').smul (c0.mul cs) fun t => (F t).2.2.1
    have k2 : ∀ a' b' c' d', Lined ε Z fun t => ((σ t ^ 2 - 1)⁻¹ * (σ t - 1)) • Swaps.put ((z t, c'), d') (Entries.wipe a' b' (y t) (s t)) := fun a' b' c' d' => (P a' b' c' d').smul (c0.mul (cs.sub continuous_const)) fun t => (F t).2.2.2.1
    have k3 : ∀ a' b' c' d', Lined ε Z fun t => ((σ t ^ 2 - 1)⁻¹ * (σ t * (σ t - 1))) • Swaps.put ((z t, c'), d') (Entries.wipe a' b' (y t) (s t)) := fun a' b' c' d' => (P a' b' c' d').smul (c0.mul (cs.mul (cs.sub continuous_const))) fun t => (F t).2.2.2.2
    by_cases bd : b = d
    · refine (congrArg (Lined ε Z) (funext fun t => ?_)).mpr ((((k3 a b c d).add (k1 c b a d)).add ((k2 a true c true).add (k0 c true a true))).add ((k2 a false c false).add (k0 c false a false)))
      rw [wipe_put, if_pos bd, Fintype.sum_bool]
      module
    · refine (congrArg (Lined ε Z) (funext fun t => ?_)).mpr ((k3 a b c d).add (k1 c b a d))
      rw [wipe_put, if_neg bd]
      module
  | zero => intro a b y _ _; simp only [map_zero]; exact Lined.zero
  | add _ _ h h' => intro a b y hy l; simp only [map_add]; exact (h a b hy l).add (h' a b hy l)
  | smul hk hb _ h => intro a b y hy l; simp only [map_smul]; exact (h a b hy l).smul hk hb

theorem Lined.close {s : X → Acts} (h : Lined ε Z s) : ∃ C, ∀ t, ‖Entries.close (s t)‖ ≤ C := by
  induction h with
  | bare => exact ⟨1, fun _ => by simp⟩
  | put _ _ _ c d _ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨max C 0, fun t => ?_⟩
    rw [close_put]
    split_ifs
    · exact (hC t).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  | zero => exact ⟨0, fun _ => by simp⟩
  | add _ _ h h' =>
    obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC'⟩ := h'
    exact ⟨C + C', fun t => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hC t) (hC' t))⟩
  | @smul k _ K hb _ _ h =>
    obtain ⟨C, hC⟩ := h
    exact ⟨K * C, fun t => by rw [map_smul, smul_eq_mul, norm_mul]; exact mul_le_mul (hb t) (hC t) (norm_nonneg _) ((norm_nonneg _).trans (hb t))⟩

/-- **Overlaps stay bounded.** -/
theorem Lined.meet {Z' : Set (X → Right)} (e : 1 / 2 < ε) {r : X → Acts} (h : Lined ε Z r) : ∀ {s : X → Acts}, Lined ε Z' s → ∃ C, ∀ t, ‖Entries.meet (bar facing (r t)) (s t)‖ ≤ C := by
  induction h with
  | bare => intro s hs; simpa only [bar_empty, meet_bare] using hs.close
  | @put z _ hz re c d _ _ ih =>
    intro s hs
    simp only [bar_put, facing, meet_put]
    exact ih (hs.wipe e c d (continuous_subtype_val.comp (bar_continuous.comp hz)) (Or.inl fun t => (Complex.conj_re _).trans (re t)))
  | zero => intro s _; exact ⟨0, fun _ => by simp⟩
  | add _ _ h h' =>
    intro s hs
    obtain ⟨C, hC⟩ := h hs
    obtain ⟨C', hC'⟩ := h' hs
    exact ⟨C + C', fun t => by rw [bar_add, map_add, LinearMap.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hC t) (hC' t))⟩
  | @smul k _ K hb _ _ h =>
    intro s hs
    obtain ⟨C, hC⟩ := h hs
    exact ⟨K * C, fun t => by rw [bar_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_conj]; exact mul_le_mul (hb t) (hC t) (norm_nonneg _) ((norm_nonneg _).trans (hb t))⟩

/-- The length of a state. -/
theorem length_sq (x : Acts) : ‖into (state x)‖ ^ 2 = ‖Entries.meet (bar facing x) x‖ := by
  have h : ∀ q : Waves, ‖into q‖ ^ 2 = ‖⟪q, q⟫_ℂ‖ := fun q => by
    rw [into.norm_map, inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  exact h _

/-- **Lengths stay bounded**, however far apart the waves are. -/
theorem Lined.length (e : 1 / 2 < ε) {s : X → Acts} (h : Lined ε Z s) : ∃ C, ∀ t, ‖into (state (s t))‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.meet e h
  refine ⟨Real.sqrt C, fun t => Real.le_sqrt_of_sq_le ?_⟩
  rw [length_sq]
  exact hC t

theorem acts_still (x : Acts) : Smooth fun _ : X => x := by
  induction x using every with
  | zero => exact Smooth.zero
  | add x y hx hy => exact hx.add hy
  | mul k x hx => exact hx.smul continuous_const
  | one w =>
    induction w with
    | nil => exact Smooth.bare
    | cons l w ih =>
      obtain ⟨⟨z, a⟩, b⟩ := l
      simp only [← put_word]
      exact ih.put continuous_const a b

/-- **The states depend continuously on the points.** -/
theorem state_continuous {s : X → Acts} (h : Smooth s) : Continuous fun t => into (state (s t)) := continuous_iff_continuousAt.mpr fun t₀ => by
  have d : Smooth fun t => s t + (-1 : ℂ) • s t₀ := h.add ((acts_still (s t₀)).smul continuous_const)
  have c := (d.bar.meet d).norm.tendsto t₀
  have z : ‖Entries.meet (bar facing (s t₀ + (-1 : ℂ) • s t₀)) (s t₀ + (-1 : ℂ) • s t₀)‖ = 0 := by
    rw [show s t₀ + (-1 : ℂ) • s t₀ = 0 by module, map_zero, norm_zero]
  rw [z] at c
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have q := (Real.continuous_sqrt.tendsto _).comp c
  rw [Real.sqrt_zero] at q
  refine q.congr fun t => ?_
  have e : into (state (s t)) - into (state (s t₀)) = into (state (s t + (-1 : ℂ) • s t₀)) := by
    rw [← map_sub, map_add, map_smul]
    congr 1
    module
  show Real.sqrt _ = _
  beta_reduce
  rw [e, ← length_sq, Real.sqrt_sq (norm_nonneg _)]

#print axioms Lined.smooth
#print axioms factor
#print axioms Lined.wipe
#print axioms Lined.close
#print axioms Lined.meet
#print axioms length_sq
#print axioms Lined.length
#print axioms acts_still
#print axioms state_continuous
end Upright
