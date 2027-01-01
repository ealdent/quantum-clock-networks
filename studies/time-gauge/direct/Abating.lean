import Steep
import Falling

/- The energy of waves without an upper limit, on a universe that grows. For every regular solution, what the energy does to the state falls like the power `-q` of the volume. -/
namespace Abating
open Complex Set Fields Steep
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] {p G : ι → Op E} {U L : Op E} {V : Submodule ℂ (ℝ → E)} {c n q a : ℝ}

/-- The whole energy at the volume `v`, and its rate. The energy of motion falls like the power `-n`, and the other part like the power `-q`. -/
noncomputable def K (p : ι → Op E) (U : Op E) (n q v : ℝ) : Op E := whole p U (v ^ (-n)) (v ^ (-q))
noncomputable def K' (p : ι → Op E) (U : Op E) (n q v : ℝ) : Op E := whole p U (-(n / v) * v ^ (-n)) (-(q / v) * v ^ (-q))

/-- The waves on a universe that grows. `V` are the regular curves of states. -/
structure Expands (V : Submodule ℂ (ℝ → E)) (p G : ι → Op E) (U L : Op E) (c n q a : ℝ) : Prop where
  waves : Waves p G U L c
  moves : ∀ b, a ≤ b → Moves V (Ici b) (K p U n q) (K' p U n q)
  a1 : 1 ≤ a
  q0 : 1 / 2 < q
  qn : q ≤ n

/-- The mean energy, and what the energy does to a state once and twice. -/
noncomputable def mean (p : ι → Op E) (U : Op E) (n q v : ℝ) (x : E) : ℝ := (⟪x, K p U n q v x⟫_ℂ).re
noncomputable def acted (p : ι → Op E) (U : Op E) (n q v : ℝ) (x : E) : ℝ := ‖K p U n q v x‖ ^ 2

theorem rate_split (v : ℝ) (x : E) : K' p U n q v x = (-(q / v) : ℝ) • K p U n q v x - ((n - q) / v * v ^ (-n) : ℝ) • motion p x := by
  simp only [K, K', whole_apply, ← coe_smul]; push_cast; module

variable (h : Expands V p G U L c n q a)
include h

theorem Expands.later {b : ℝ} (ab : a ≤ b) : Expands V p G U L c n q b := ⟨h.waves, fun t bt => h.moves t (ab.trans bt), h.a1.trans ab, h.q0, h.qn⟩

theorem Expands.sym (v : ℝ) : (K p U n q v).IsSymmetric := h.waves.symK _ _

theorem Expands.v0 {v : ℝ} (hv : v ∈ Ici a) : 0 < v := by have := h.a1; have := mem_Ici.mp hv; linarith

theorem Expands.mean_nonneg {v : ℝ} (hv : v ∈ Ici a) (x : E) : 0 ≤ mean p U n q v x := by have := h.v0 hv; exact h.waves.whole_nonneg (by positivity) (by positivity) x

theorem Expands.pace {v : ℝ} (hv : v ∈ Ici a) : 0 ≤ (n - q) / v * v ^ (-n) := by have := h.v0 hv; have := sub_nonneg.mpr h.qn; positivity

/-- The expansion takes away energy. -/
theorem Expands.fall₁ {v : ℝ} (hv : v ∈ Ici a) (x : E) : (⟪x, K' p U n q v x⟫_ℂ).re ≤ -(q / v) * mean p U n q v x := by
  have := mul_nonneg (h.pace hv) (h.waves.motion_nonneg x)
  rw [rate_split, inner_sub_right, ← coe_smul, ← coe_smul, inner_smul_right, inner_smul_right, sub_re, re_ofReal_mul, re_ofReal_mul]
  unfold mean; linarith

theorem Expands.fall₂ {v : ℝ} (hv : v ∈ Ici a) (x : E) :
    2 * (⟪K' p U n q v x, K p U n q v x⟫_ℂ).re ≤ -(2 * q / v) * acted p U n q v x + (n - q) / v * v ^ (-n) * (c * (v ^ (-q) * ‖x‖ ^ 2 + mean p U n q v x)) := by
  have v0 := h.v0 hv
  have k := mul_le_mul_of_nonneg_left (h.waves.along (s := v ^ (-n)) (w := v ^ (-q)) (by positivity) (by positivity) x) (h.pace hv)
  have e : (⟪K' p U n q v x, K p U n q v x⟫_ℂ).re = -(q / v) * acted p U n q v x - (n - q) / v * v ^ (-n) * (⟪motion p x, K p U n q v x⟫_ℂ).re := by
    rw [rate_split, inner_sub_left, ← coe_smul, ← coe_smul, inner_smul_left, inner_smul_left, conj_ofReal, conj_ofReal, sub_re, re_ofReal_mul, re_ofReal_mul, re_self, acted]
  have e2 : 2 * q / v = 2 * (q / v) := by ring
  rw [e, e2]
  unfold mean K at *
  linarith

theorem Expands.fall₃ {v : ℝ} (hv : v ∈ Ici a) (x : E) :
    2 * (⟪K' p U n q v x, K p U n q v (K p U n q v x)⟫_ℂ).re + (⟪K p U n q v x, K' p U n q v (K p U n q v x)⟫_ℂ).re ≤
      -(2 * q / v) * mean p U n q v (K p U n q v x) + (n - q) / v * v ^ (-n) * (3 * c * ((v ^ (-q)) ^ 2 * ‖x‖ ^ 2 + acted p U n q v x + c * v ^ (-n) * (v ^ (-q) * ‖x‖ ^ 2 + mean p U n q v x)) + acted p U n q v x) := by
  have v0 := h.v0 hv
  have k := h.waves.along_twice (s := v ^ (-n)) (w := v ^ (-q)) (by positivity) x
  have l := mul_le_mul_of_nonneg_left (h.waves.act_le (s := v ^ (-n)) (w := v ^ (-q)) (by positivity) (by positivity) x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) h.waves.c0)
  have m := h.mean_nonneg hv (K p U n q v x)
  have m' : 0 ≤ q / v * mean p U n q v (K p U n q v x) := mul_nonneg (div_nonneg (by linarith [h.q0]) v0.le) m
  have e : 2 * (⟪K' p U n q v x, K p U n q v (K p U n q v x)⟫_ℂ).re + (⟪K p U n q v x, K' p U n q v (K p U n q v x)⟫_ℂ).re =
      -(3 * q / v) * mean p U n q v (K p U n q v x) - (n - q) / v * v ^ (-n) * (2 * (⟪motion p x, K p U n q v (K p U n q v x)⟫_ℂ).re + (⟪K p U n q v x, motion p (K p U n q v x)⟫_ℂ).re) := by
    rw [rate_split, rate_split, inner_sub_left, inner_sub_right]
    simp only [← coe_smul, inner_smul_left, inner_smul_right, conj_ofReal, sub_re, re_ofReal_mul, mean]
    ring
  rw [e]
  have k' := mul_le_mul_of_nonneg_left (show -(3 * c * ((v ^ (-q)) ^ 2 * ‖x‖ ^ 2 + acted p U n q v x + c * v ^ (-n) * (v ^ (-q) * ‖x‖ ^ 2 + mean p U n q v x)) + acted p U n q v x) ≤
    2 * (⟪motion p x, K p U n q v (K p U n q v x)⟫_ℂ).re + (⟪K p U n q v x, motion p (K p U n q v x)⟫_ℂ).re by unfold mean acted K at *; linarith) (h.pace hv)
  have e2 : 3 * q / v = 2 * q / v + q / v := by ring
  rw [e2]; linarith

omit h in
/-- The rate of a product of two moving states. -/
theorem paired {D : Set ℝ} {u z : ℝ → E} {u' z' : E} {s : ℝ} (du : HasDerivWithinAt u u' D s) (dz : HasDerivWithinAt z z' D s) :
    HasDerivWithinAt (fun s => (⟪u s, z s⟫_ℂ).re) ((⟪u', z s⟫_ℂ).re + (⟪u s, z'⟫_ℂ).re) D s := by
  refine (reCLM.hasFDerivAt.comp_hasDerivWithinAt s (du.inner ℂ dz)).congr_deriv ?_
  simp only [reCLM_apply, add_re]; ring

/-- The rates of the three energies on a moving state. -/
theorem Expands.rate₁ {u u' : ℝ → E} (hu : u ∈ V) (du : ∀ s ∈ Ici a, HasDerivWithinAt u (u' s) (Ici a) s) {v : ℝ} (hv : v ∈ Ici a) :
    HasDerivWithinAt (fun v => mean p U n q v (u v)) ((⟪u v, K' p U n q v (u v)⟫_ℂ).re + 2 * (⟪u' v, K p U n q v (u v)⟫_ℂ).re) (Ici a) v := by
  refine (paired (du v hv) ((h.moves a le_rfl u hu u' du).2 v hv)).congr_deriv ?_
  rw [inner_add_right, add_re, ← h.sym v (u v) (u' v), re_flip (K p U n q v (u v))]; ring

theorem Expands.rate₂ {u u' : ℝ → E} (hu : u ∈ V) (du : ∀ s ∈ Ici a, HasDerivWithinAt u (u' s) (Ici a) s) {v : ℝ} (hv : v ∈ Ici a) :
    HasDerivWithinAt (fun v => acted p U n q v (u v)) (2 * (⟪K' p U n q v (u v), K p U n q v (u v)⟫_ℂ).re + 2 * (⟪K p U n q v (u' v), K p U n q v (u v)⟫_ℂ).re) (Ici a) v := by
  have d := (h.moves a le_rfl u hu u' du).2 v hv
  have e : (fun v => acted p U n q v (u v)) = fun v => (⟪K p U n q v (u v), K p U n q v (u v)⟫_ℂ).re := by funext v; rw [re_self, acted]
  rw [e]
  refine (paired d d).congr_deriv ?_
  rw [re_flip (K p U n q v (u v)), inner_add_left, add_re]; ring

theorem Expands.rate₃ {u u' : ℝ → E} (hu : u ∈ V) (du : ∀ s ∈ Ici a, HasDerivWithinAt u (u' s) (Ici a) s) {v : ℝ} (hv : v ∈ Ici a) :
    HasDerivWithinAt (fun v => mean p U n q v (K p U n q v (u v))) (2 * (⟪K' p U n q v (u v), K p U n q v (K p U n q v (u v))⟫_ℂ).re + (⟪K p U n q v (u v), K' p U n q v (K p U n q v (u v))⟫_ℂ).re +
      2 * (⟪K p U n q v (u' v), K p U n q v (K p U n q v (u v))⟫_ℂ).re) (Ici a) v := by
  obtain ⟨m, d⟩ := h.moves a le_rfl u hu u' du
  refine (h.rate₁ m d hv).congr_deriv ?_
  rw [inner_add_left, add_re]; ring

omit h in
/-- Schrödinger's equation for a regular state. -/
structure Lives (V : Submodule ℂ (ℝ → E)) (p : ι → Op E) (U : Op E) (κ n q a : ℝ) (ψ : ℝ → E) : Prop where
  mem : ψ ∈ V
  law : ∀ v ∈ Ici a, HasDerivWithinAt ψ (-(I * κ) • (ψ v + (1 / 2 : ℂ) • K p U n q v (ψ v))) (Ici a) v

variable {κ : ℝ} {x y ψ : ℝ → E}

omit h in
theorem real_of (A : Op E) (sA : A.IsSymmetric) (u : E) : (⟪u, A u⟫_ℂ).im = 0 := by
  have : (starRingEnd ℂ) ⟪u, A u⟫_ℂ = ⟪u, A u⟫_ℂ := by rw [inner_conj_symm, sA]
  exact conj_eq_iff_im.mp this

/-- What the start of a solution of the equation without time says about all later energies. -/
noncomputable def size (p : ι → Op E) (U : Op E) (n q v : ℝ) (x y : E) : ℝ := ‖y‖ ^ 2 + ‖x‖ ^ 2 + mean p U n q v x
noncomputable def heat (p : ι → Op E) (U : Op E) (n q v : ℝ) (x y : E) : ℝ := mean p U n q v y + mean p U n q v x + acted p U n q v x
noncomputable def force (p : ι → Op E) (U : Op E) (n q v : ℝ) (x y : E) : ℝ := acted p U n q v y + acted p U n q v x + mean p U n q v (K p U n q v x)

omit h in
theorem acted_nonneg (v : ℝ) (x : E) : 0 ≤ acted p U n q v x := sq_nonneg _

theorem Expands.size_nonneg {v : ℝ} (hv : v ∈ Ici a) (x y : E) : 0 ≤ size p U n q v x y := by have := h.mean_nonneg hv x; unfold size; positivity
theorem Expands.heat_nonneg {v : ℝ} (hv : v ∈ Ici a) (x y : E) : 0 ≤ heat p U n q v x y := by have := h.mean_nonneg hv x; have := h.mean_nonneg hv y; have := acted_nonneg (p := p) (U := U) (n := n) (q := q) v x; unfold heat; positivity
theorem Expands.force_nonneg {v : ℝ} (hv : v ∈ Ici a) (x y : E) : 0 ≤ force p U n q v x y := by
  have := h.mean_nonneg hv (K p U n q v x); have := acted_nonneg (p := p) (U := U) (n := n) (q := q) v x; have := acted_nonneg (p := p) (U := U) (n := n) (q := q) v y; unfold force; positivity

theorem Expands.size_falls (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) : AntitoneOn (fun v => size p U n q v (x v) (y v)) (Ici a) := by
  have d : ∀ v ∈ Ici a, HasDerivWithinAt (fun v => size p U n q v (x v) (y v)) (⟪x v, K' p U n q v (x v)⟫_ℂ).re (Ici a) v := fun v hv => by
    have e : (fun v => size p U n q v (x v) (y v)) = fun v => (⟪y v, y v⟫_ℂ).re + (⟪x v, x v⟫_ℂ).re + mean p U n q v (x v) := by funext v; rw [re_self, re_self, size]
    rw [e]
    refine (((paired (t.second v hv) (t.second v hv)).add (paired (t.first v hv) (t.first v hv))).add (h.rate₁ t.x_in t.first hv)).congr_deriv ?_
    simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, conj_ofReal, neg_re, re_ofReal_mul, inner_add_left, inner_add_right, add_re, re_flip (y v) (x v), re_flip (y v) (K p U n q v (x v))]
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) (fun v hv => (d v hv).continuousWithinAt) (fun v hv => (d v (interior_subset hv)).mono interior_subset) fun v hv => ?_
  have hv := interior_subset hv
  have := mul_nonneg (div_nonneg (by linarith [h.q0]) (h.v0 hv).le : 0 ≤ q / v) (h.mean_nonneg hv (x v))
  linarith [h.fall₁ hv (x v)]

/-- **The energy of every regular solution of the equation without time falls.** -/
theorem Expands.pushed (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) : ∃ A' B' : ℝ → ℝ,
    Falling.Pushed (fun v => heat p U n q v (x v) (y v)) A' (fun v => force p U n q v (x v) (y v)) B' a c n q (size p U n q a (x a) (y a)) := by
  have low : ∀ v ∈ Ici a, ‖x v‖ ^ 2 + ‖y v‖ ^ 2 ≤ size p U n q a (x a) (y a) := fun v hv => by
    refine le_trans ?_ (h.size_falls t left_mem_Ici hv hv)
    have := h.mean_nonneg hv (x v); simp only [size]; linarith
  have w0 : ∀ v ∈ Ici a, 0 ≤ v ^ (-q) := fun v hv => Real.rpow_nonneg (h.v0 hv).le _
  have s0 : ∀ v ∈ Ici a, 0 ≤ v ^ (-n) := fun v hv => Real.rpow_nonneg (h.v0 hv).le _
  have qv : ∀ v ∈ Ici a, 0 ≤ q / v := fun v hv => div_nonneg (by linarith [h.q0]) (h.v0 hv).le
  have c0 := h.waves.c0
  refine ⟨_, _, h.a1, c0, by linarith [h.q0], h.qn, h.size_nonneg left_mem_Ici _ _, fun v hv => h.heat_nonneg hv _ _, fun v hv => h.force_nonneg hv _ _,
    fun v hv => ((h.rate₁ t.y_in t.second hv).add (h.rate₁ t.x_in t.first hv)).add (h.rate₂ t.x_in t.first hv),
    fun v hv => ((h.rate₂ t.y_in t.second hv).add (h.rate₂ t.x_in t.first hv)).add (h.rate₃ t.x_in t.first hv), fun v hv => ?_, fun v hv => ?_⟩
  · have r1 := h.fall₁ hv (y v)
    have r2 := h.fall₁ hv (x v)
    have r3 := h.fall₂ hv (x v)
    have z : 2 * (⟪-((κ : ℂ) • (x v + K p U n q v (x v))), K p U n q v (y v)⟫_ℂ).re + 2 * (⟪(κ : ℂ) • y v, K p U n q v (x v)⟫_ℂ).re + 2 * (⟪K p U n q v ((κ : ℂ) • y v), K p U n q v (x v)⟫_ℂ).re = 0 := by
      have a1 : ⟪x v, K p U n q v (y v)⟫_ℂ = ⟪K p U n q v (x v), y v⟫_ℂ := (h.sym v _ _).symm
      simp only [map_smul, inner_neg_left, inner_smul_left, conj_ofReal, neg_re, re_ofReal_mul, inner_add_left, add_re, a1, re_flip (y v) (K p U n q v (x v)), re_flip (K p U n q v (y v)) (K p U n q v (x v))]
      ring
    have m1 : v ^ (-q) * ‖x v‖ ^ 2 + mean p U n q v (x v) ≤ v ^ (-q) * size p U n q a (x a) (y a) + heat p U n q v (x v) (y v) := by
      have := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans (low v hv)) (w0 v hv)
      have := h.mean_nonneg hv (y v); have := acted_nonneg (p := p) (U := U) (n := n) (q := q) v (x v)
      unfold heat; linarith
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m1 c0) (h.pace hv)
    have m3 := mul_nonneg (qv v hv) (acted_nonneg (p := p) (U := U) (n := n) (q := q) v (x v))
    have e2 : 2 * q / v = 2 * (q / v) := by ring
    rw [e2] at r3
    simp only [heat] at *
    linarith
  · have r1 := h.fall₂ hv (y v)
    have r2 := h.fall₂ hv (x v)
    have r3 := h.fall₃ hv (x v)
    have z : 2 * (⟪K p U n q v (-((κ : ℂ) • (x v + K p U n q v (x v)))), K p U n q v (y v)⟫_ℂ).re + 2 * (⟪K p U n q v ((κ : ℂ) • y v), K p U n q v (x v)⟫_ℂ).re +
        2 * (⟪K p U n q v ((κ : ℂ) • y v), K p U n q v (K p U n q v (x v))⟫_ℂ).re = 0 := by
      simp only [map_smul, map_neg, map_add, inner_neg_left, inner_smul_left, conj_ofReal, neg_re, re_ofReal_mul, inner_add_left, add_re, re_flip (K p U n q v (y v))]
      ring
    have w1 := w0 v hv
    have s1 := s0 v hv
    have ml := low v hv
    have a1 := acted_nonneg (p := p) (U := U) (n := n) (q := q) v (x v)
    have a2 := acted_nonneg (p := p) (U := U) (n := n) (q := q) v (y v)
    have a3 := h.mean_nonneg hv (K p U n q v (x v))
    have m1 : (v ^ (-q) * ‖y v‖ ^ 2 + mean p U n q v (y v)) + (v ^ (-q) * ‖x v‖ ^ 2 + mean p U n q v (x v)) ≤ v ^ (-q) * size p U n q a (x a) (y a) + heat p U n q v (x v) (y v) := by
      have := mul_le_mul_of_nonneg_left ml w1
      unfold heat; linarith
    have m1' : v ^ (-q) * ‖x v‖ ^ 2 + mean p U n q v (x v) ≤ v ^ (-q) * size p U n q a (x a) (y a) + heat p U n q v (x v) (y v) := by
      have := h.mean_nonneg hv (y v); have := mul_nonneg w1 (sq_nonneg ‖y v‖); linarith
    have m2 : (v ^ (-q)) ^ 2 * ‖x v‖ ^ 2 ≤ (v ^ (-q)) ^ 2 * size p U n q a (x a) (y a) := by gcongr; linarith [sq_nonneg ‖y v‖]
    have m3 : acted p U n q v (x v) ≤ force p U n q v (x v) (y v) := by unfold force; linarith
    have m4 := mul_le_mul_of_nonneg_left (show c * (v ^ (-q) * ‖y v‖ ^ 2 + mean p U n q v (y v)) + c * (v ^ (-q) * ‖x v‖ ^ 2 + mean p U n q v (x v)) +
        (3 * c * ((v ^ (-q)) ^ 2 * ‖x v‖ ^ 2 + acted p U n q v (x v) + c * v ^ (-n) * (v ^ (-q) * ‖x v‖ ^ 2 + mean p U n q v (x v))) + acted p U n q v (x v)) ≤
      c * (v ^ (-q) * size p U n q a (x a) (y a) + heat p U n q v (x v) (y v)) + 3 * c * ((v ^ (-q)) ^ 2 * size p U n q a (x a) (y a) + force p U n q v (x v) (y v) + c * v ^ (-n) * (v ^ (-q) * size p U n q a (x a) (y a) + heat p U n q v (x v) (y v))) + force p U n q v (x v) (y v) by
        rw [← mul_add, ← add_assoc]; gcongr) (h.pace hv)
    simp only [force] at *
    linarith

/-- **The energy of every regular solution of Schrödinger's equation falls.** -/
theorem Expands.pushed_lives (l : Lives V p U κ n q a ψ) {N : ℝ} (hN : ‖ψ a‖ ^ 2 ≤ N) : (∀ v ∈ Ici a, ‖ψ v‖ ^ 2 = ‖ψ a‖ ^ 2) ∧ ∃ A' B' C' : ℝ → ℝ,
    Falling.Pushed (fun v => mean p U n q v (ψ v)) A' (fun v => acted p U n q v (ψ v)) B' a c n q N ∧
      Falling.Pushed (fun v => mean p U n q v (ψ v)) A' (fun v => acted p U n q v (ψ v) + mean p U n q v (K p U n q v (ψ v))) C' a c n q N := by
  have still : ∀ v ∈ Ici a, ‖ψ v‖ ^ 2 = ‖ψ a‖ ^ 2 := fun v hv => by
    have d : ∀ v ∈ Ici a, HasDerivWithinAt (fun v => ‖ψ v‖ ^ 2) 0 (Ici a) v := fun v hv => by
      have e : (fun v => ‖ψ v‖ ^ 2) = fun v => (⟪ψ v, ψ v⟫_ℂ).re := by funext v; rw [re_self]
      rw [e]
      refine (paired (l.law v hv) (l.law v hv)).congr_deriv ?_
      have r := real_of _ (h.sym v) (ψ v)
      have r' : (⟪ψ v, ψ v⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
      rw [re_flip _ (ψ v)]
      simp [inner_smul_right, inner_add_right, r, r']
    exact (convex_Ici a).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun v => ‖ψ v‖ ^ 2) (fun v hv => (d v hv).differentiableWithinAt) (fun v hv => by
      rw [(d v hv).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici a v hv)]; ext; simp) hv left_mem_Ici
  -- The energy commutes with itself. So Schrödinger's equation does not change any of its means, only the expansion does.
  have z0 : ∀ v u, (⟪-(I * κ) • (u + (1 / 2 : ℂ) • K p U n q v u), K p U n q v u⟫_ℂ).re = 0 := fun v u => by
    have r := real_of _ (h.sym v) u
    have r' : (⟪K p U n q v u, K p U n q v u⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
    simp [inner_smul_left, inner_add_left, r, r']
  have k0 : ∀ v u, K p U n q v (-(I * κ) • (u + (1 / 2 : ℂ) • K p U n q v u)) = -(I * κ) • (K p U n q v u + (1 / 2 : ℂ) • K p U n q v (K p U n q v u)) := fun v u => by simp only [map_smul, map_add]
  have z1 : ∀ v u, (⟪-(I * κ) • (u + (1 / 2 : ℂ) • K p U n q v u), u⟫_ℂ).re = 0 := fun v u => by
    have r := real_of _ (h.sym v) u
    rw [← h.sym v] at r
    have r' : (⟪u, u⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
    simp [inner_smul_left, inner_add_left, r, r']
  have c0 := h.waves.c0
  have N0 : 0 ≤ N := (sq_nonneg _).trans hN
  have w0 : ∀ v ∈ Ici a, 0 ≤ v ^ (-q) := fun v hv => Real.rpow_nonneg (h.v0 hv).le _
  have s0 : ∀ v ∈ Ici a, 0 ≤ v ^ (-n) := fun v hv => Real.rpow_nonneg (h.v0 hv).le _
  have q0 : 0 ≤ q := by linarith [h.q0]
  have dA := fun v (hv : v ∈ Ici a) => h.rate₁ l.mem l.law hv
  have dB := fun v (hv : v ∈ Ici a) => h.rate₂ l.mem l.law hv
  have dC := fun v (hv : v ∈ Ici a) => h.rate₃ l.mem l.law hv
  simp only [k0] at dB dC
  simp only [z0, z1, mul_zero, add_zero] at dA dB dC
  have leA : ∀ v ∈ Ici a, (⟪ψ v, K' p U n q v (ψ v)⟫_ℂ).re ≤ -(q / v) * mean p U n q v (ψ v) + (n - q) / v * v ^ (-n) * (c * (v ^ (-q) * N + mean p U n q v (ψ v))) := fun v hv => by
    have := h.fall₁ hv (ψ v)
    have := mul_nonneg (h.pace hv) (mul_nonneg c0 (add_nonneg (mul_nonneg (w0 v hv) N0) (h.mean_nonneg hv (ψ v))))
    linarith
  have m1 : ∀ v ∈ Ici a, c * (v ^ (-q) * ‖ψ v‖ ^ 2 + mean p U n q v (ψ v)) ≤ c * (v ^ (-q) * N + mean p U n q v (ψ v)) := fun v hv => by have := w0 v hv; rw [still v hv]; gcongr
  have m2 : ∀ v ∈ Ici a, (v ^ (-q)) ^ 2 * ‖ψ v‖ ^ 2 ≤ (v ^ (-q)) ^ 2 * N := fun v hv => by rw [still v hv]; gcongr
  refine ⟨still, _, _, _, ⟨h.a1, c0, q0, h.qn, N0, fun v hv => h.mean_nonneg hv _, fun v _ => acted_nonneg v _, dA, dB, leA, fun v hv => ?_⟩,
    ⟨h.a1, c0, q0, h.qn, N0, fun v hv => h.mean_nonneg hv _, fun v hv => add_nonneg (acted_nonneg v _) (h.mean_nonneg hv _), dA, fun v hv => (dB v hv).add (dC v hv), leA, fun v hv => ?_⟩⟩
  · have k := h.fall₂ hv (ψ v)
    have e1 := h.mean_nonneg hv (ψ v)
    have e2 := acted_nonneg (p := p) (U := U) (n := n) (q := q) v (ψ v)
    have w1 := w0 v hv
    have s1 := s0 v hv
    have m3 : 0 ≤ 3 * c * ((v ^ (-q)) ^ 2 * N + acted p U n q v (ψ v) + c * v ^ (-n) * (v ^ (-q) * N + mean p U n q v (ψ v))) := by positivity
    have := mul_le_mul_of_nonneg_left (show c * (v ^ (-q) * ‖ψ v‖ ^ 2 + mean p U n q v (ψ v)) ≤ c * (v ^ (-q) * N + mean p U n q v (ψ v)) + 3 * c * ((v ^ (-q)) ^ 2 * N + acted p U n q v (ψ v) + c * v ^ (-n) * (v ^ (-q) * N + mean p U n q v (ψ v))) + acted p U n q v (ψ v) by linarith [m1 v hv]) (h.pace hv)
    linarith
  · have k2 := h.fall₂ hv (ψ v)
    have k3 := h.fall₃ hv (ψ v)
    have e3 := h.mean_nonneg hv (K p U n q v (ψ v))
    have w1 := w0 v hv
    have s1 := s0 v hv
    have n1 := m1 v hv
    have n2 := m2 v hv
    have n3 : v ^ (-q) * ‖ψ v‖ ^ 2 ≤ v ^ (-q) * N := by rw [still v hv]; gcongr
    have := mul_le_mul_of_nonneg_left (show c * (v ^ (-q) * ‖ψ v‖ ^ 2 + mean p U n q v (ψ v)) + (3 * c * ((v ^ (-q)) ^ 2 * ‖ψ v‖ ^ 2 + acted p U n q v (ψ v) + c * v ^ (-n) * (v ^ (-q) * ‖ψ v‖ ^ 2 + mean p U n q v (ψ v))) + acted p U n q v (ψ v)) ≤
      c * (v ^ (-q) * N + mean p U n q v (ψ v)) + 3 * c * ((v ^ (-q)) ^ 2 * N + (acted p U n q v (ψ v) + mean p U n q v (K p U n q v (ψ v))) + c * v ^ (-n) * (v ^ (-q) * N + mean p U n q v (ψ v))) + (acted p U n q v (ψ v) + mean p U n q v (K p U n q v (ψ v))) by
        rw [← add_assoc]; gcongr <;> linarith) (h.pace hv)
    linarith

#print axioms Expands.fall₃
#print axioms Expands.size_falls
#print axioms Expands.pushed
#print axioms Expands.pushed_lives
end Abating
