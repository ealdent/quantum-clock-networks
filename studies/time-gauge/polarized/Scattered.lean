import Behind

/- **Waves that are far apart do not see each other.** Take states with waves on one upright line. If all distances between the waves of the one and of the other grow without limit, then the overlap goes over into the product of the overlaps with empty space. -/
namespace Scattered
open Swaps Mirror Weave Entries Relations Conjugate Nearby Glide Upright Strike Wakes Trains Behind
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {X : Type*} [TopologicalSpace X] {F : Filter X} {ε : ℝ} {Z Z' : Set (X → Right)}

/-- Sums of states on the line with numbers in front that go to zero. -/
inductive Fading (F : Filter X) (ε : ℝ) (Z : Set (X → Right)) : (X → Acts) → Prop
  | zero : Fading F ε Z fun _ => 0
  | add {r s : X → Acts} : Fading F ε Z r → Fading F ε Z s → Fading F ε Z fun t => r t + s t
  | part {k : X → ℂ} (hk : Continuous k) {C : ℝ} (b : ∀ t, ‖k t‖ ≤ C) (l : Tendsto k F (𝓝 0)) {s : X → Acts} : Lined ε Z s → Fading F ε Z fun t => k t • s t

theorem Fading.smul {f : X → Acts} (h : Fading F ε Z f) {k : X → ℂ} (hk : Continuous k) {C : ℝ} (b : ∀ t, ‖k t‖ ≤ C) : Fading F ε Z fun t => k t • f t := by
  induction h with
  | zero => simp only [smul_zero]; exact Fading.zero
  | add _ _ h h' => simp only [smul_add]; exact h.add h'
  | @part j hj K bj l s hs =>
    simp only [smul_smul]
    refine Fading.part (hk.mul hj) (C := C * K) (fun t => ?_) ?_ hs
    · rw [norm_mul]
      exact mul_le_mul (b t) (bj t) (norm_nonneg _) ((norm_nonneg _).trans (b t))
    · refine squeeze_zero_norm (a := fun t => C * ‖j t‖) (fun t => ?_) (by simpa using l.norm.const_mul C)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b t) (norm_nonneg _)

theorem Fading.put {f : X → Acts} (h : Fading F ε Z f) {z : X → Right} (mem : z ∈ Z) (hz : Continuous z) (re : ∀ t, (z t).1.re = ε) (c d : Bool) : Fading F ε Z fun t => Swaps.put ((z t, c), d) (f t) := by
  induction h with
  | zero => simp only [map_zero]; exact Fading.zero
  | add _ _ h h' => simp only [map_add]; exact h.add h'
  | part hj bj l hs => simp only [map_smul]; exact Fading.part hj bj l (hs.put mem hz re c d)

/-- Overlaps with such sums go to zero. -/
theorem Fading.meet (e : 1 / 2 < ε) {f : X → Acts} (h : Fading F ε Z' f) {r : X → Acts} (hr : Lined ε Z r) : Tendsto (fun t => Entries.meet (bar facing (r t)) (f t)) F (𝓝 0) := by
  induction h with
  | zero => simpa only [map_zero] using tendsto_const_nhds
  | add _ _ h h' => simpa only [map_add, add_zero] using h.add h'
  | @part j hj K bj l s hs =>
    obtain ⟨C, hC⟩ := hr.meet e hs
    refine squeeze_zero_norm (a := fun t => ‖j t‖ * C) (fun t => ?_) (by simpa using l.norm.mul_const C)
    rw [map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

theorem Fading.close (e : 1 / 2 < ε) {f : X → Acts} (h : Fading F ε Z f) : Tendsto (fun t => Entries.close (f t)) F (𝓝 0) := by
  have := h.meet e (r := fun _ => bare) (Z := Z) Lined.bare
  simpa only [bar_empty, meet_bare] using this

omit [TopologicalSpace X] in
theorem far_inv {σ : X → ℂ} (h : Tendsto (fun t => ‖σ t‖) F atTop) (c : ℂ) : Tendsto (fun t => (σ t + c)⁻¹) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have g : Tendsto (fun t => ‖σ t + c‖) F atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖c‖) h)
    have := norm_sub_norm_le (σ t) (-c)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  simpa only [norm_inv] using g.inv_tendsto_atTop

/-- **A question far away from all waves** changes a state by a sum that goes to zero only. -/
theorem past (e : 1 / 2 < ε) {s : X → Acts} (h : Lined ε Z s) {y : X → ℂ} (hy : Continuous y) (line : (∀ t, (y t).re = ε) ∨ ∀ t, (y t).re = -ε) (away : ∀ z ∈ Z, Tendsto (fun t => ‖y t + (z t).1‖) F atTop) :
    ∀ a b : Bool, Fading F ε Z fun t => wipe a b (y t) (s t) + (-(if a = b then 1 else 0 : ℂ)) • s t := by
  induction h with
  | bare =>
    intro a b
    refine (congrArg (Fading F ε Z) (funext fun t => ?_)).mpr Fading.zero
    rw [wipe_bare]
    split_ifs <;> simp
  | @put z mem hz re c d s hs ih =>
    intro a b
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
    have G := fun t => factor r0 (hr t).1 (hr t).2
    have n1 : ∀ t, σ t - 1 ≠ 0 := fun t => norm_pos_iff.mp (r0.trans_le (hr t).1)
    have n2 : ∀ t, σ t + 1 ≠ 0 := fun t => norm_pos_iff.mp (r0.trans_le (hr t).2)
    have f : ∀ t, σ t ^ 2 - 1 = (σ t - 1) * (σ t + 1) := fun t => by ring
    have l1 : Tendsto (fun t => (σ t - 1)⁻¹) F (𝓝 0) := by simpa only [sub_eq_add_neg] using far_inv (away z mem) (-1)
    have l2 : Tendsto (fun t => (σ t + 1)⁻¹) F (𝓝 0) := far_inv (away z mem) 1
    have c0 : Continuous fun t => (σ t ^ 2 - 1)⁻¹ := ((cs.pow 2).sub continuous_const).inv₀ fun t => (G t).1
    have P : ∀ a' b' c' d', Lined ε Z fun t => Swaps.put ((z t, c'), d') (wipe a' b' (y t) (s t)) := fun a' b' c' d' => (hs.wipe e a' b' hy line).put mem hz re c' d'
    have k0 : ∀ a' b' c' d', Fading F ε Z fun t => (σ t ^ 2 - 1)⁻¹ • Swaps.put ((z t, c'), d') (wipe a' b' (y t) (s t)) := fun a' b' c' d' =>
      Fading.part c0 (fun t => (G t).2.1) (by
        have := l1.mul l2
        rw [mul_zero] at this
        exact this.congr fun t => by rw [f, mul_inv]) (P a' b' c' d')
    have k1 : ∀ a' b' c' d', Fading F ε Z fun t => ((σ t ^ 2 - 1)⁻¹ * σ t) • Swaps.put ((z t, c'), d') (wipe a' b' (y t) (s t)) := fun a' b' c' d' =>
      Fading.part (c0.mul cs) (fun t => (G t).2.2.1) (by
        have := (l1.add l2).const_mul (1 / 2)
        rw [add_zero, mul_zero] at this
        exact this.congr fun t => by
          have := n1 t
          have := n2 t
          rw [f]
          field_simp
          ring) (P a' b' c' d')
    have k2 : ∀ a' b' c' d', Fading F ε Z fun t => ((σ t ^ 2 - 1)⁻¹ * (σ t - 1)) • Swaps.put ((z t, c'), d') (wipe a' b' (y t) (s t)) := fun a' b' c' d' =>
      Fading.part (c0.mul (cs.sub continuous_const)) (fun t => (G t).2.2.2.1) (l2.congr fun t => by
        have := n1 t
        have := n2 t
        rw [f]
        field_simp) (P a' b' c' d')
    have k3 : ∀ a' b' c' d', Fading F ε Z fun t => (-(σ t + 1)⁻¹) • Swaps.put ((z t, c'), d') (wipe a' b' (y t) (s t)) := fun a' b' c' d' =>
      Fading.part (cs.add continuous_const |>.inv₀ n2).neg (C := r⁻¹) (fun t => by rw [norm_neg, norm_inv]; exact inv_anti₀ r0 (hr t).2) (by simpa using l2.neg) (P a' b' c' d')
    have main := (ih a b).put mem hz re c d
    have first : ∀ t, (σ t ^ 2 - 1)⁻¹ * (σ t * (σ t - 1)) = 1 + -(σ t + 1)⁻¹ := fun t => by
      have := n1 t
      have := n2 t
      rw [f]
      field_simp
      ring
    by_cases bd : b = d
    · refine (congrArg (Fading F ε Z) (funext fun t => ?_)).mpr (main.add (((k3 a b c d).add (k1 c b a d)).add ((k2 a true c true).add (k0 c true a true) |>.add ((k2 a false c false).add (k0 c false a false)))))
      rw [wipe_put, if_pos bd, Fintype.sum_bool, map_add, map_smul]
      have := first t
      simp only [σ] at this ⊢
      linear_combination (norm := module) this • Swaps.put ((z t, c), d) (wipe a b (y t) (s t))
    · refine (congrArg (Fading F ε Z) (funext fun t => ?_)).mpr (main.add ((k3 a b c d).add (k1 c b a d)))
      rw [wipe_put, if_neg bd, map_add, map_smul]
      have := first t
      simp only [σ] at this ⊢
      linear_combination (norm := module) this • Swaps.put ((z t, c), d) (wipe a b (y t) (s t))
  | zero => intro a b; simp only [map_zero, smul_zero, add_zero]; exact Fading.zero
  | add _ _ h h' =>
    intro a b
    refine (congrArg (Fading F ε Z) (funext fun t => ?_)).mpr ((h a b).add (h' a b))
    rw [map_add]
    module
  | @smul k hk C hb s _ h =>
    intro a b
    refine (congrArg (Fading F ε Z) (funext fun t => ?_)).mpr ((h a b).smul hk hb)
    rw [map_smul]
    module

/-- **Overlaps of states whose waves are far apart** go over into products. -/
theorem split (e : 1 / 2 < ε) {r : X → Acts} (h : Lined ε Z r) : ∀ {s : X → Acts}, Lined ε Z' s → (∀ z ∈ Z, ∀ z' ∈ Z', Tendsto (fun t => ‖conj (z t).1 + (z' t).1‖) F atTop) →
    Tendsto (fun t => meet (bar facing (r t)) (s t) - conj (close (r t)) * close (s t)) F (𝓝 0) := by
  induction h with
  | bare =>
    intro s _ _
    simpa only [bar_empty, meet_bare, close_bare, map_one, one_mul, sub_self] using tendsto_const_nhds
  | @put z mem hz re c d r hr ih =>
    intro s hs away
    have p := past (F := F) e hs (y := fun t => conj (z t).1) (continuous_subtype_val.comp (bar_continuous.comp hz)) (Or.inl fun t => (Complex.conj_re _).trans (re t)) (away z mem) c d
    have m := (p.meet e hr).add ((ih hs away).const_mul (if c = d then 1 else 0 : ℂ))
    rw [mul_zero, add_zero] at m
    refine m.congr fun t => ?_
    rw [bar_put, facing, meet_put, close_put, map_add, map_smul, smul_eq_mul]
    show _ = meet _ (wipe c d (conj (z t).1) (s t)) - _
    split_ifs
    · ring
    · rw [map_zero]; ring
  | zero => intro s _ _; simpa using tendsto_const_nhds
  | add _ _ h h' =>
    intro s hs away
    have := (h hs away).add (h' hs away)
    rw [add_zero] at this
    refine this.congr fun t => ?_
    rw [bar_add, map_add, map_add, map_add, LinearMap.add_apply]
    ring
  | @smul k hk C hb r _ h =>
    intro s hs away
    refine squeeze_zero_norm (a := fun t => C * ‖meet (bar facing (r t)) (s t) - conj (close (r t)) * close (s t)‖) (fun t => ?_) (by simpa using (h hs away).norm.const_mul C)
    rw [bar_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, mul_assoc, ← mul_sub, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

#print axioms Fading.smul
#print axioms Fading.put
#print axioms Fading.meet
#print axioms Fading.close
#print axioms far_inv
#print axioms past
#print axioms split
end Scattered
