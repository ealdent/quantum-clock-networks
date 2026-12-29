import Upheld
import Linear
import Mathlib.Analysis.SpecificLimits.Basic

/- Every solution of the equation without time belongs to exactly one pair of histories that obey Schrödinger's equation, and every pair belongs to exactly one solution. -/
namespace Paired
open Complex Set Filter Topology Sinks Beside Upheld
open scoped InnerProductSpace

section general
variable {Z : Type*} [NormedAddCommGroup Z]

/-- The solutions of a linear equation: there is one through every state at every value, and none can grow or shrink by more than the factor `C`. -/
structure Flow (a C : ℝ) (P : (ℝ → Z) → Prop) : Prop where
  C0 : 0 ≤ C
  sub : ∀ z z', P z → P z' → P (fun v => z v - z' v)
  ext : ∀ S, a ≤ S → ∀ c, ∃ z, P z ∧ z S = c
  stab : ∀ z, P z → ∀ v w, a ≤ v → a ≤ w → ‖z v‖ ≤ C * ‖z w‖

/-- If solutions of two equations that agree at one value stay close at all later values, then each solution of the first has exactly one solution of the second that it approaches. -/
theorem match_one [CompleteSpace Z] {a C D : ℝ} {P Q : (ℝ → Z) → Prop} (hP : Flow a C P) (hQ : Flow a D Q) {ε : ℝ → ℝ} (ε0 : ∀ S, a ≤ S → 0 ≤ ε S) (fades : Tendsto ε atTop (𝓝 0))
    (near : ∀ z z', P z → Q z' → ∀ S v, a ≤ S → S ≤ v → z S = z' S → ‖z v - z' v‖ ≤ ε S * ‖z S‖) {z : ℝ → Z} (hz : P z) :
    ∃ z', Q z' ∧ (∀ v, a ≤ v → ‖z v - z' v‖ ≤ C * D ^ 2 * ε v * ‖z a‖) ∧
      ∀ z'', Q z'' → Tendsto (fun v => z v - z'' v) atTop (𝓝 0) → ∀ v, a ≤ v → z'' v = z' v := by
  have C0 := hP.C0
  have D0 := hQ.C0
  have pick : ∀ S : ℝ, ∃ b, a ≤ S → Q b ∧ b S = z S := fun S => by
    by_cases h : a ≤ S
    · obtain ⟨b, hb⟩ := hQ.ext S h (z S); exact ⟨b, fun _ => hb⟩
    · exact ⟨z, fun k => absurd k h⟩
  choose b hb using pick
  have two : ∀ S T, a ≤ S → S ≤ T → ∀ v, a ≤ v → ‖b S v - b T v‖ ≤ D * (ε S * (C * ‖z a‖)) := fun S T hS ST v hv => by
    have hT := hS.trans ST
    obtain ⟨q1, e1⟩ := hb S hS
    obtain ⟨q2, e2⟩ := hb T hT
    have n := near z (b S) hz q1 S T hS ST e1.symm
    calc _ ≤ D * ‖b S T - b T T‖ := hQ.stab _ (hQ.sub _ _ q1 q2) v T hv hT
      _ = D * ‖z T - b S T‖ := by rw [e2, norm_sub_rev]
      _ ≤ D * (ε S * ‖z S‖) := by gcongr
      _ ≤ _ := by gcongr; exacts [ε0 S hS, hP.stab z hz S a hS le_rfl]
  have small : Tendsto (fun S => D * (ε S * (C * ‖z a‖))) atTop (𝓝 0) := by simpa using (fades.mul_const (C * ‖z a‖)).const_mul D
  have cau : CauchySeq fun n : ℕ => b (a + n) a := by
    refine Metric.cauchySeq_iff'.mpr fun δ hδ => ?_
    have t : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := (((small.comp t).eventually_lt_const hδ)).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (two _ _ (by simp) (by gcongr) a le_rfl).trans_lt hN
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete cau
  obtain ⟨z', hz', el⟩ := hQ.ext a le_rfl l
  have lim : ∀ S, a ≤ S → ‖b S a - l‖ ≤ D * (ε S * (C * ‖z a‖)) := fun S hS => by
    refine le_of_tendsto ((tendsto_const_nhds.sub hl).norm) ?_
    have t : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
    filter_upwards [t.eventually_ge_atTop S] with n hn using two S _ hS hn a le_rfl
  refine ⟨z', hz', fun v hv => ?_, fun z'' hz'' h v hv => ?_⟩
  · obtain ⟨q, e⟩ := hb v hv
    calc _ = ‖b v v - z' v‖ := by rw [e]
      _ ≤ D * ‖b v a - z' a‖ := hQ.stab _ (hQ.sub _ _ q hz') v a hv le_rfl
      _ ≤ D * (D * (ε v * (C * ‖z a‖))) := by rw [el]; gcongr; exact lim v hv
      _ = _ := by ring
  · have t1 : Tendsto (fun v => C * D ^ 2 * ε v * ‖z a‖) atTop (𝓝 0) := by simpa using (fades.const_mul (C * D ^ 2)).mul_const ‖z a‖
    have t2 : Tendsto (fun v => z v - z' v) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ t1
      filter_upwards [eventually_ge_atTop a] with v hv
      obtain ⟨q, e⟩ := hb v hv
      calc _ = ‖b v v - z' v‖ := by rw [e]
        _ ≤ D * ‖b v a - z' a‖ := hQ.stab _ (hQ.sub _ _ q hz') v a hv le_rfl
        _ ≤ D * (D * (ε v * (C * ‖z a‖))) := by rw [el]; gcongr; exact lim v hv
        _ = _ := by ring
    have t3 : Tendsto (fun w => D * ‖z'' w - z' w‖) atTop (𝓝 0) := by
      have : Tendsto (fun w => D * ‖(z w - z' w) - (z w - z'' w)‖) atTop (𝓝 0) := by simpa using ((t2.sub h).norm).const_mul D
      refine this.congr fun w => ?_
      congr 2; abel
    have : ‖z'' v - z' v‖ ≤ 0 := ge_of_tendsto t3 (by
      filter_upwards [eventually_ge_atTop a] with w hw using hQ.stab _ (hQ.sub _ _ hz'' hz') v w hv hw)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K K' : ℝ → E →L[ℂ] E} {q M m a κ : ℝ}

/-- The energy from the start on, and before that the same as at the start. -/
noncomputable def held (K : ℝ → E →L[ℂ] E) (a v : ℝ) : E →L[ℝ] E := (K (max a v)).restrictScalars ℝ

theorem held_cont (h : Holds K K' q M m a) : Continuous (held K a) := by
  have c : ContinuousOn K (Ici a) := fun v hv => (h.der v hv).continuousAt.continuousWithinAt
  exact (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous.comp (c.comp_continuous (continuous_const.max continuous_id) fun v => le_max_left a v)

theorem top_le (h : Holds K K' q M m a) {v : ℝ} (hv : a ≤ v) : top q M a v ≤ M := by
  have : (a / v) ^ q ≤ 1 := Real.rpow_le_one (div_nonneg h.a0.le (h.a0.le.trans hv)) (div_le_one_of_le₀ hv (h.a0.le.trans hv)) (by linarith [h.q0])
  have := h.M0
  unfold top; nlinarith

theorem held_le (h : Holds K K' q M m a) (v : ℝ) : ‖held K a v‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ h.M0.le fun x => (act_le h (le_max_left a v) x).trans (by gcongr; exact top_le h (le_max_left a v))

/-- Schrödinger's equation has a solution through every state at every volume. -/
theorem lives [CompleteSpace E] (h : Holds K K' q M m a) {S : ℝ} (hS : a ≤ S) (κ : ℝ) (c : E) : ∃ ψ, Lives K κ a ψ ∧ ψ S = c := by
  let J : E →L[ℝ] E := ((-(I * κ)) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let L : ℝ → E →L[ℝ] E := fun v => J ∘L (ContinuousLinearMap.id ℝ E + (1 / 2 : ℝ) • held K a v)
  have cL : Continuous L := by
    have := held_cont h
    exact (continuous_const.clm_comp (continuous_const.add (this.const_smul (1 / 2 : ℝ))))
  obtain ⟨ψ, e, d⟩ := Linear.through (w := a - 1) (S := S) (C := ‖J‖ * (‖ContinuousLinearMap.id ℝ E‖ + 1 / 2 * M)) cL (fun v => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    rw [norm_smul]
    have := held_le h v
    norm_num
    linarith) (by linarith) c
  refine ⟨ψ, fun v hv => (d v (by linarith)).congr_deriv ?_, e⟩
  simp only [L, J, held, max_eq_right hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  congr 2
  rw [← Complex.coe_smul]; norm_num

/-- So does the equation without time. -/
theorem timeless [CompleteSpace E] (h : Holds K K' q M m a) {S : ℝ} (hS : a ≤ S) (κ : ℝ) (c : E × E) : ∃ g f, Timeless K κ a g f ∧ (g S, f S) = c := by
  let J : E →L[ℝ] E := ((-(I * κ)) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let σ : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  let L₀ : E × E →L[ℝ] E × E := (J ∘L ContinuousLinearMap.fst ℝ E E).prod (-(J ∘L ContinuousLinearMap.snd ℝ E E))
  let L₁ : E →L[ℝ] E × E := ((1 / 2 : ℝ) • J).prod (-((1 / 2 : ℝ) • J))
  let L : ℝ → E × E →L[ℝ] E × E := fun v => L₀ + L₁ ∘L (held K a v ∘L σ)
  have cL : Continuous L := continuous_const.add (continuous_const.clm_comp ((held_cont h).clm_comp continuous_const))
  obtain ⟨z, e, d⟩ := Linear.through (w := a - 1) (S := S) (C := ‖L₀‖ + ‖L₁‖ * (M * ‖σ‖)) cL (fun v => by
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    exact held_le h v) (by linarith) c
  have half : ∀ x : E, (1 / 2 : ℝ) • x = (1 / 2 : ℂ) • x := fun x => by rw [← Complex.coe_smul]; norm_num
  refine ⟨fun v => (z v).1, fun v => (z v).2, ⟨fun v hv => ?_, fun v hv => ?_⟩, e⟩
  · refine ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt v (d v (by linarith))).congr_deriv ?_
    simp only [L, L₀, L₁, J, σ, held, max_eq_right hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.neg_apply, Prod.fst_add, half]
    module
  · refine ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt v (d v (by linarith))).congr_deriv ?_
    simp only [L, L₀, L₁, J, σ, held, max_eq_right hv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.neg_apply, Prod.snd_add, half]
    module

theorem minus {K : ℝ → E →L[ℂ] E} {κ a : ℝ} {g f g₂ f₂ : ℝ → E} (t : Timeless K κ a g f) (t₂ : Timeless K κ a g₂ f₂) : Timeless K κ a (fun v => g v - g₂ v) (fun v => f v - f₂ v) := by
  refine ⟨fun v hv => ((t.grow v hv).sub (t₂.grow v hv)).congr_deriv ?_, fun v hv => ((t.shrink v hv).sub (t₂.shrink v hv)).congr_deriv ?_⟩
  all_goals
    rw [show g v - g₂ v + (f v - f₂ v) = (g v + f v) - (g₂ v + f₂ v) by abel, map_sub]
    module

theorem less {K : ℝ → E →L[ℂ] E} {κ a : ℝ} {ψ ψ₂ : ℝ → E} (t : Lives K κ a ψ) (t₂ : Lives K κ a ψ₂) : Lives K κ a (fun v => ψ v - ψ₂ v) := fun v hv =>
  ((t v hv).sub (t₂ v hv)).congr_deriv (by rw [map_sub]; module)

/-- What is there at one volume bounds what is there at every other one, earlier or later. -/
theorem both_ways [CompleteSpace E] (h : Holds K K' q M m a) {g f : ℝ → E} (t : Timeless K κ a g f) {v w : ℝ} (hv : a ≤ v) (hw : a ≤ w) :
    ‖g v‖ ^ 2 + ‖f v‖ ^ 2 ≤ most M m * (‖g w‖ ^ 2 + ‖f w‖ ^ 2) := by
  rcases le_total w v with l | l
  · exact bounded h t hw l
  · obtain ⟨g₂, f₂, t₂, e⟩ := timeless h hv κ (g v, -f v)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have s := (shared h t t₂ hv).trans (shared h t t₂ hw).symm
    have b := bounded h t₂ hv l
    rw [e1, e2, norm_neg] at b
    rw [e1, e2, inner_neg_right, sub_neg_eq_add] at s
    have s' : ‖g v‖ ^ 2 + ‖f v‖ ^ 2 ≤ ‖g w‖ * ‖g₂ w‖ + ‖f w‖ * ‖f₂ w‖ := by
      have := congrArg Complex.re s
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      have r : ((‖g v‖ : ℂ) ^ 2 + (‖f v‖ : ℂ) ^ 2).re = ‖g v‖ ^ 2 + ‖f v‖ ^ 2 := by norm_cast
      have l1 := (re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (g w) (g₂ w))
      have l2 := (neg_le_abs _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (f w) (f₂ w)))
      calc _ = ((‖g v‖ : ℂ) ^ 2 + (‖f v‖ : ℂ) ^ 2).re := r.symm
        _ = (⟪g w, g₂ w⟫_ℂ).re - (⟪f w, f₂ w⟫_ℂ).re := by rw [← sub_re]; exact this
        _ ≤ _ := by linarith
    set N := ‖g v‖ ^ 2 + ‖f v‖ ^ 2
    have N0 : 0 ≤ N := by positivity
    have B1 := most_ge h
    have B0 : 0 ≤ most M m := by linarith
    have k : N ^ 2 ≤ (‖g w‖ ^ 2 + ‖f w‖ ^ 2) * (most M m * N) := by
      calc N ^ 2 ≤ (‖g w‖ * ‖g₂ w‖ + ‖f w‖ * ‖f₂ w‖) ^ 2 := pow_le_pow_left₀ N0 s' 2
        _ ≤ (‖g w‖ ^ 2 + ‖f w‖ ^ 2) * (‖g₂ w‖ ^ 2 + ‖f₂ w‖ ^ 2) := by nlinarith [sq_nonneg (‖g w‖ * ‖f₂ w‖ - ‖f w‖ * ‖g₂ w‖)]
        _ ≤ _ := by gcongr
    rcases N0.eq_or_lt with z | p
    · rw [← z]; positivity
    · nlinarith

/-- The distance to Schrödinger's equation at the volume `v`. -/
noncomputable def far (q M m a κ v : ℝ) : ℝ := 4 * most M m ^ 2 * √(2 * gap q M m a κ v)

theorem flow_timeless [CompleteSpace E] (h : Holds K K' q M m a) (κ : ℝ) : Flow (Z := E × E) a (2 * most M m) (fun z => Timeless K κ a (fun v => (z v).1) (fun v => (z v).2)) where
  C0 := by have := most_ge h; linarith
  sub := fun z z' t t' => minus t t'
  ext := fun S hS c => by
    obtain ⟨g, f, t, e⟩ := timeless h hS κ c
    exact ⟨fun v => (g v, f v), t, e⟩
  stab := fun z t v w hv hw => by
    have b := both_ways h t hv hw
    have B1 := most_ge h
    have B0 : 0 ≤ most M m := by linarith
    have n1 : ‖(z w).1‖ ^ 2 ≤ ‖z w‖ ^ 2 := by gcongr; exact norm_fst_le _
    have n2 : ‖(z w).2‖ ^ 2 ≤ ‖z w‖ ^ 2 := by gcongr; exact norm_snd_le _
    have c : most M m * (‖(z w).1‖ ^ 2 + ‖(z w).2‖ ^ 2) ≤ (2 * most M m * ‖z w‖) ^ 2 := by
      calc _ ≤ most M m * (‖z w‖ ^ 2 + ‖z w‖ ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg B0 (sub_nonneg.mpr B1)) (sq_nonneg ‖z w‖), mul_nonneg B0 (sq_nonneg ‖z w‖)]
    refine max_le ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by positivity) <;> nlinarith [sq_nonneg ‖(z v).1‖, sq_nonneg ‖(z v).2‖]
where le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem flow_lives [CompleteSpace E] (h : Holds K K' q M m a) (κ : ℝ) : Flow (Z := E × E) a 1 (fun z => Lives K κ a (fun v => (z v).1) ∧ Lives K (-κ) a (fun v => (z v).2)) where
  C0 := one_pos.le
  sub := fun z z' t t' => ⟨less t.1 t'.1, less t.2 t'.2⟩
  ext := fun S hS c => by
    obtain ⟨ψ, l, e⟩ := lives h hS κ c.1
    obtain ⟨χ, l', e'⟩ := lives h hS (-κ) c.2
    exact ⟨fun v => (ψ v, χ v), ⟨l, l'⟩, Prod.ext e e'⟩
  stab := fun z t v w hv hw => by
    rw [one_mul, Prod.norm_def, Prod.norm_def, steady h t.1 hv hw, steady h t.2 hv hw]

/-- Both parts stay close to Schrödinger's equation, if they agree with it at one volume. -/
theorem near_both (h : Holds K K' q M m a) {z z' : ℝ → E × E} (t : Timeless K κ a (fun v => (z v).1) (fun v => (z v).2)) (l : Lives K κ a (fun v => (z' v).1) ∧ Lives K (-κ) a (fun v => (z' v).2))
    {S v : ℝ} (hS : a ≤ S) (Sv : S ≤ v) (e : z S = z' S) : ‖z v - z' v‖ ≤ √(2 * gap q M m a κ S) * ‖z S‖ := by
  have g0 := gap_nonneg (κ := κ) h hS
  have b1 := stay h t l.1 hS Sv (by simp [e])
  have b2 := stay h (turned t) l.2 hS Sv (by simp [e])
  have g1 : gap q M m a (-κ) S = gap q M m a κ S := by simp [gap]
  rw [g1, add_comm] at b2
  have n1 : ‖(z S).1‖ ^ 2 ≤ ‖z S‖ ^ 2 := by gcongr; exact norm_fst_le _
  have n2 : ‖(z S).2‖ ^ 2 ≤ ‖z S‖ ^ 2 := by gcongr; exact norm_snd_le _
  have c : gap q M m a κ S * (‖(z S).1‖ ^ 2 + ‖(z S).2‖ ^ 2) ≤ (√(2 * gap q M m a κ S) * ‖z S‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ gap q M m a κ S * (‖z S‖ ^ 2 + ‖z S‖ ^ 2) := by gcongr
      _ = _ := by ring
  exact max_le ((abs_le_of_sq_le_sq' (b1.trans c) (by positivity)).2) ((abs_le_of_sq_le_sq' (b2.trans c) (by positivity)).2)

theorem gap_root (h : Holds K K' q M m a) : Tendsto (fun S => √(2 * gap q M m a κ S)) atTop (𝓝 0) := by
  have := (((gap_fades (κ := κ) h).const_mul 2).sqrt)
  simpa using this

/-- **One time, exactly.** The equation without time has nothing in it but pairs of histories in one time. Each of its solutions goes over into one pair that obeys Schrödinger's equation, one for the growing and one for the shrinking universe,
    and no other pair does. The waves may act on each other directly in any way. -/
theorem to_one_time [CompleteSpace E] (h : Holds K K' q M m a) {g f : ℝ → E} (t : Timeless K κ a g f) :
    ∃ ψ χ, (Lives K κ a ψ ∧ Lives K (-κ) a χ) ∧ (∀ v, a ≤ v → ‖g v - ψ v‖ ≤ far q M m a κ v * max ‖g a‖ ‖f a‖ ∧ ‖f v - χ v‖ ≤ far q M m a κ v * max ‖g a‖ ‖f a‖) ∧
      ∀ ψ' χ', Lives K κ a ψ' → Lives K (-κ) a χ' → Tendsto (fun v => g v - ψ' v) atTop (𝓝 0) → Tendsto (fun v => f v - χ' v) atTop (𝓝 0) → ∀ v, a ≤ v → ψ' v = ψ v ∧ χ' v = χ v := by
  obtain ⟨z', hz', n, u⟩ := match_one (flow_timeless h κ) (flow_lives h κ) (fun S _ => Real.sqrt_nonneg _) (gap_root h) (fun z z' p l S v hS Sv e => near_both h p l hS Sv e) (z := fun v => (g v, f v)) t
  have B1 := most_ge h
  have B0 : 0 ≤ most M m := by linarith
  have k : ∀ v, 2 * most M m * 1 ^ 2 * √(2 * gap q M m a κ v) * ‖((g a, f a) : E × E)‖ ≤ far q M m a κ v * max ‖g a‖ ‖f a‖ := fun v => by
    rw [Prod.norm_mk, far]
    have : 2 * most M m * 1 ^ 2 ≤ 4 * most M m ^ 2 := by nlinarith
    gcongr
  refine ⟨fun v => (z' v).1, fun v => (z' v).2, hz', fun v hv => ?_, fun ψ' χ' l l' t1 t2 v hv => ?_⟩
  · have := (n v hv).trans (k v)
    exact ⟨(norm_fst_le _).trans this, (norm_snd_le _).trans this⟩
  · have := u (fun v => (ψ' v, χ' v)) ⟨l, l'⟩ (by simpa using t1.prodMk_nhds t2) v hv
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **And nothing is missing.** Every pair of histories in one time comes from exactly one solution of the equation without time. -/
theorem from_one_time [CompleteSpace E] (h : Holds K K' q M m a) {ψ χ : ℝ → E} (l : Lives K κ a ψ) (l' : Lives K (-κ) a χ) :
    ∃ g f, Timeless K κ a g f ∧ (∀ v, a ≤ v → ‖g v - ψ v‖ ≤ far q M m a κ v * max ‖ψ a‖ ‖χ a‖ ∧ ‖f v - χ v‖ ≤ far q M m a κ v * max ‖ψ a‖ ‖χ a‖) ∧
      ∀ g' f', Timeless K κ a g' f' → Tendsto (fun v => g' v - ψ v) atTop (𝓝 0) → Tendsto (fun v => f' v - χ v) atTop (𝓝 0) → ∀ v, a ≤ v → g' v = g v ∧ f' v = f v := by
  obtain ⟨z', hz', n, u⟩ := match_one (flow_lives h κ) (flow_timeless h κ) (fun S _ => Real.sqrt_nonneg _) (gap_root h)
    (fun z z' p l S v hS Sv e => by rw [norm_sub_rev, e]; exact near_both h l p hS Sv e.symm) (z := fun v => (ψ v, χ v)) ⟨l, l'⟩
  have k : ∀ v, 1 * (2 * most M m) ^ 2 * √(2 * gap q M m a κ v) * ‖((ψ a, χ a) : E × E)‖ = far q M m a κ v * max ‖ψ a‖ ‖χ a‖ := fun v => by
    rw [Prod.norm_mk, far]; ring
  refine ⟨fun v => (z' v).1, fun v => (z' v).2, hz', fun v hv => ?_, fun g' f' t t1 t2 v hv => ?_⟩
  · have := (n v hv).trans (k v).le
    rw [norm_sub_rev] at this
    exact ⟨(norm_fst_le _).trans this, (norm_snd_le _).trans this⟩
  · have := u (fun v => (g' v, f' v)) t (by simpa using t1.neg.prodMk_nhds t2.neg) v hv
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Every reading agrees.** The mean of any bounded quantity in the growing part of a solution and in its history in one time differ by at most a number that goes to zero. This holds for the hands of every clock. -/
theorem readings {g ψ : E} {d : ℝ} (A : E →L[ℂ] E) (near : ‖g - ψ‖ ≤ d) : ‖⟪g, A g⟫_ℂ - ⟪ψ, A ψ⟫_ℂ‖ ≤ ‖A‖ * d * (‖g‖ + ‖ψ‖) := by
  have e : ⟪g, A g⟫_ℂ - ⟪ψ, A ψ⟫_ℂ = ⟪g - ψ, A g⟫_ℂ + ⟪ψ, A (g - ψ)⟫_ℂ := by rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have d0 := (norm_nonneg _).trans near
  rw [e]
  calc _ ≤ ‖g - ψ‖ * ‖A g‖ + ‖ψ‖ * ‖A (g - ψ)‖ := (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ d * (‖A‖ * ‖g‖) + ‖ψ‖ * (‖A‖ * d) := by gcongr; exacts [A.le_opNorm g, (A.le_opNorm _).trans (by gcongr)]
    _ = _ := by ring

theorem far_fades (h : Holds K K' q M m a) : Tendsto (far q M m a κ) atTop (𝓝 0) := by
  have := (gap_root (κ := κ) h).const_mul (4 * most M m ^ 2)
  rw [mul_zero] at this
  exact this

end Paired

#print axioms Paired.match_one
#print axioms Paired.lives
#print axioms Paired.timeless
#print axioms Paired.both_ways
#print axioms Paired.to_one_time
#print axioms Paired.from_one_time
#print axioms Paired.far_fades
#print axioms Paired.readings
