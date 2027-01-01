import Trial
import Equation
import Holds
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/- What the solutions of the constraint do when the universe is large: the waves
   keep their amplitude, and the matter turns with one time. -/
namespace Lasts
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Equation

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {w : World n V} {D : ℝ → Shape n → V →L[ℂ] V}

/-- The trial solution keeps its size. -/
theorem size_wave {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) {s : ℝ} (h : 0 < s) : ‖pack (wave w ε φ s)‖ = ‖pack φ‖ := by
  have g := (Trial.runs (w := w) hε hφ cφ).good h
  have e : ∀ x, ‖pack (wave w ε φ s) x‖ = ‖pack φ x‖ := fun x => by rw [g.2.1, pack_at hφ.continuous cφ]; exact norm_dress w.sym _ _ _ _ _ x
  exact le_antisymm (norm_mono fun x => (e x).le) (norm_mono fun x => (e x).ge)

/-- What the energies add to the trial solution dies out. -/
theorem lift_dies {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) :
    Tendsto (fun s => pack (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) atTop (𝓝 0) := by
  obtain ⟨u₀, hu₀⟩ := cφ.exists_bound_of_continuousOn w.smooth.continuous.continuousOn
  have q1 := w.q1
  have fast := w.fast
  have r0 := w.r0
  have z : ∀ p : ℝ, p < 0 → Tendsto (fun s : ℝ => s ^ p) atTop (𝓝 0) := fun p hp => by
    have := tendsto_rpow_neg_atTop (by linarith : 0 < -p); rwa [neg_neg] at this
  have t : Tendsto (fun s => (w.b₂ s / 2 * |u₀| + w.b₃ s / 2 * ‖w.H‖) * ‖pack φ‖) atTop (𝓝 0) := by
    have := (((((z (w.r - 2 * w.q) (by linarith)).const_mul (1 / w.k ^ 2)).div_const 2).mul_const |u₀|).add
      ((((z (-2 * w.q) (by linarith)).const_mul (1 / w.k ^ 2)).div_const 2).mul_const ‖w.H‖)).mul_const ‖pack φ‖
    simpa only [mul_zero, zero_div, zero_mul, add_zero] using this
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_gt_atTop 0] with s h
  obtain ⟨-, b2, b3⟩ := Holds.b_pos (w := w) h
  have c0 : 0 ≤ w.b₂ s / 2 * |u₀| + w.b₃ s / 2 * ‖w.H‖ := by positivity
  have sm : ContDiff ℝ 0 (wave w ε φ s) := (dress_smooth (m := 2) w.smooth ε _ _ _ hφ).of_le (by norm_num)
  have ct : Continuous (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) :=
    ((continuous_ofReal.comp (continuous_const.mul w.smooth.continuous)).smul sm.continuous).add (continuous_const.smul (w.H.continuous.comp sm.continuous))
  have cs : HasCompactSupport (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) := bounded cφ fun x hx => by
    simp only [Trial.lift, (out hε hφ hx s).1, map_zero, smul_zero, add_zero]
  have := norm_mono (f := pack (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) (g := ((w.b₂ s / 2 * |u₀| + w.b₃ s / 2 * ‖w.H‖ : ℝ) : ℂ) • pack φ) fun x => by
    rw [smul_at, pack_at ct cs, pack_at hφ.continuous cφ, norm_smul, norm_real, Real.norm_of_nonneg c0]
    have e : ‖wave w ε φ s x‖ = ‖φ x‖ := norm_dress w.sym _ _ _ _ _ x
    by_cases hx : x ∈ tsupport φ
    · have := norm_lift (w := w) (by linarith : 0 ≤ w.b₂ s / 2) (by linarith : 0 ≤ w.b₃ s / 2) (f := wave w ε φ s) ((hu₀ x hx).trans (le_abs_self u₀))
      rwa [e] at this
    · simp only [Trial.lift, (out hε hφ hx s).1, map_zero, smul_zero, add_zero, norm_zero]; positivity
  rwa [norm_smul, norm_real, Real.norm_of_nonneg c0] at this

/-- The assumptions on what else acts on the matter: it thins out like s^(-p). -/
structure Thins (w : World n V) (D : ℝ → Shape n → V →L[ℂ] V) (d p m : ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × Shape n => D p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)
  d0 : 0 ≤ d
  small : ∀ s, 1 ≤ s → ∀ x, ‖D s x‖ ≤ d * s ^ (-p)
  one : 1 < m
  waves : m ≤ 3 * w.q - 2 * w.r
  matter : m ≤ w.q + p

variable {d p m : ℝ}

omit [CompleteSpace V] in
theorem Thins.two (T : Thins w D d p m) : m ≤ w.q + 2 := by have := T.waves; have := w.slow; linarith

/-- The distance between a solution and the trial solution. -/
noncomputable def gap (w : World n V) (ε : ℝ) (φ : Shape n → V) (Ψ : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := amp w Ψ s x + (-1 : ℂ) • wave w ε φ s x
noncomputable def lag (w : World n V) (ε : ℝ) (φ : Shape n → V) (Ψ Ψ' : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := mom w Ψ Ψ' s x + (-1 : ℂ) • rate w ε φ s x

/-- **A solution stays near the trial solution for ever.** The constant M and the
    size S depend on the universe alone, and B on the state φ. The distance at a
    size t is at most M times the distance at the size a plus B a^(1-m). -/
theorem stays (T : Thins w D d p m) : ∃ S M : ℝ, 1 ≤ S ∧ 0 ≤ M ∧ ∀ ε : ℝ, ε * ε = 1 → ∀ φ : Shape n → V, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Ψ Ψ' : ℝ → Shape n → V, Solves w D Ψ Ψ' → ∀ a t, S ≤ a → a ≤ t →
      ‖pack (gap w ε φ Ψ t)‖ ≤ M * (Real.sqrt (Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') a) + B * a ^ (1 - m)) ∧
        ‖pack (lag w ε φ Ψ Ψ' t)‖ ≤ M * (Real.sqrt (Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') a) + B * a ^ (1 - m)) := by
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (Holds.dip_small w)
  have k0 := w.k0
  have q1 := w.q1
  have m1 := T.one
  have q0 : 0 ≤ w.q := by linarith
  let A := (d + w.q / 2 * (w.q / 2 + 1)) / w.k
  have A0 : 0 ≤ A := by have := T.d0; simp only [A]; positivity
  refine ⟨max S₀ 1, 2 * Real.exp (2 * A / (m - 1) + 1 / 2), le_max_right _ _, by positivity, fun ε hε φ hφ cφ => ?_⟩
  obtain ⟨B, B0, hB⟩ := miss_small (w := w) hε hφ cφ T.waves
  refine ⟨(A * ‖pack φ‖ + B) / (m - 1), div_nonneg (by positivity) (by linarith), fun Ψ Ψ' sol a t ha hat => ?_⟩
  have a1 : 1 ≤ a := (le_max_right _ _).trans ha
  have R1 := Equation.runs T.cont sol
  have R2 := Trial.runs (w := w) hε hφ cφ
  have R := R1.add R2 (-1)
  have dip : ∀ s, a ≤ s → Holds.dip w s ≤ 1 / 2 := fun s h => hS s ((le_max_left _ _).trans (ha.trans h))
  have key := Holds.bound R m1 A0 (by positivity : 0 ≤ A * ‖pack φ‖ + B) (fun s hs => ?_) a1 dip hat
  · have := Holds.norm_le_size R (by linarith : 0 < t) (dip t hat)
    change ‖pack (gap w ε φ Ψ t)‖ ≤ 2 * Real.sqrt (Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') t) at this
    have low : ‖pack (lag w ε φ Ψ Ψ' t)‖ ^ 2 + 1 / 2 * ‖pack (gap w ε φ Ψ t)‖ ^ 2 ≤ Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') t := Holds.size_low R (by linarith : 0 < t) (dip t hat)
    have v : ‖pack (lag w ε φ Ψ Ψ' t)‖ ≤ Real.sqrt (Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') t) :=
      Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans low)
    have r0 := Real.sqrt_nonneg (Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') t)
    have two : 2 * Real.sqrt (Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') t) ≤ _ := mul_le_mul_of_nonneg_left key two_pos.le
    rw [mul_assoc]
    exact ⟨this.trans two, (v.trans (by linarith)).trans two⟩
  · have s0 : 0 < s := by linarith
    have pc := pace_pos (w := w) s0
    have g1 := R1.good s0
    have g2 := R2.good s0
    have g := R.good s0
    have p1 := rest_small T.cont T.d0 T.small T.matter T.two sol hs
    have p2 := hB s hs
    have e1 : pack (fun x => rest w D Ψ s x + (-1 : ℂ) • miss w ε φ s x) = pack (rest w D Ψ s) - pack (miss w ε φ s) := by
      ext x; rw [g.2.2.2.1, sub_at, g1.2.2.2.1, g2.2.2.2.1]; module
    have e2 : pack (amp w Ψ s) = pack (fun x => amp w Ψ s x + (-1 : ℂ) • wave w ε φ s x) + pack (wave w ε φ s) := by
      ext x; rw [add_at, g.2.1, g1.2.1, g2.2.1]; module
    have n1 : ‖pack (amp w Ψ s)‖ ≤ ‖pack (fun x => amp w Ψ s x + (-1 : ℂ) • wave w ε φ s x)‖ + ‖pack φ‖ := by
      rw [← size_wave (w := w) hε hφ cφ s0]
      conv_lhs => rw [e2]
      exact norm_add_le _ _
    have P := Real.rpow_pos_of_pos s0 (-m)
    rw [e1]
    calc _ ≤ w.pace s * (‖pack (rest w D Ψ s)‖ + ‖pack (miss w ε φ s)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) pc.le
      _ = w.pace s * ‖pack (rest w D Ψ s)‖ + w.pace s * ‖pack (miss w ε φ s)‖ := mul_add _ _ _
      _ ≤ A * ‖pack (amp w Ψ s)‖ * s ^ (-m) + B * s ^ (-m) := add_le_add p1 p2
      _ ≤ A * (‖pack (fun x => amp w Ψ s x + (-1 : ℂ) • wave w ε φ s x)‖ + ‖pack φ‖) * s ^ (-m) + B * s ^ (-m) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n1 A0) P.le) le_rfl
      _ = _ := by ring

/-- **A solution that starts like the trial solution at a large size a follows it
    for ever**, up to an error of at most B a^(1-m). -/
theorem follows (T : Thins w D d p m) {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) :
    ∃ S B : ℝ, 1 ≤ S ∧ ∀ Ψ Ψ' : ℝ → Shape n → V, Solves w D Ψ Ψ' → ∀ a t, S ≤ a → a ≤ t →
      (∀ x, amp w Ψ a x = wave w ε φ a x) → (∀ x, mom w Ψ Ψ' a x = rate w ε φ a x) →
        ‖pack (amp w Ψ t) - pack (wave w ε φ t)‖ ≤ B * a ^ (1 - m) ∧ ‖pack (mom w Ψ Ψ' t) - pack (rate w ε φ t)‖ ≤ B * a ^ (1 - m) := by
  obtain ⟨S, M, S1, -, h⟩ := stays T
  obtain ⟨B, -, hB⟩ := h ε hε φ hφ cφ
  refine ⟨S, M * B, S1, fun Ψ Ψ' sol a t ha hat h1 h2 => ?_⟩
  have t0 : 0 < t := by linarith
  have R1 := Equation.runs T.cont sol
  have R2 := Trial.runs (w := w) hε hφ cφ
  have e : pack (amp w Ψ t) - pack (wave w ε φ t) = pack (gap w ε φ Ψ t) := by
    ext x
    have g : pack (gap w ε φ Ψ t) x = amp w Ψ t x + (-1 : ℂ) • wave w ε φ t x := ((R1.add R2 (-1)).good t0).2.1 x
    rw [sub_at, (R1.good t0).2.1, (R2.good t0).2.1, g]; module
  have e' : pack (mom w Ψ Ψ' t) - pack (rate w ε φ t) = pack (lag w ε φ Ψ Ψ' t) := by
    ext x
    have g : pack (lag w ε φ Ψ Ψ' t) x = mom w Ψ Ψ' t x + (-1 : ℂ) • rate w ε φ t x := ((R1.add R2 (-1)).good t0).2.2.1 x
    rw [sub_at, (R1.good t0).2.2.1, (R2.good t0).2.2.1, g]; module
  have z1 : gap w ε φ Ψ a = 0 := by funext x; simp only [gap, h1, Pi.zero_apply]; module
  have z2 : lag w ε φ Ψ Ψ' a = 0 := by funext x; simp only [lag, h2, Pi.zero_apply]; module
  have p0 : pack (0 : Shape n → V) = 0 := by ext x; exact pack_at (f := 0) continuous_const HasCompactSupport.zero x
  have s0 : Holds.size w (gap w ε φ Ψ) (lag w ε φ Ψ Ψ') a = 0 := by
    simp only [Holds.size, Stays.total, Holds.load, z1, z2, p0, norm_zero, inner_zero_left]; norm_num
  have := hB Ψ Ψ' sol a t ha hat
  rw [s0, Real.sqrt_zero, zero_add, ← mul_assoc] at this
  rwa [e, e']

/-- The part of a solution that turns with the sign ε. -/
noncomputable def grown (w : World n V) (ε : ℝ) (Ψ Ψ' : ℝ → Shape n → V) (s : ℝ) : States n V := half ε (pack (amp w Ψ s)) (pack (mom w Ψ Ψ' s))

/-- The rate of the trial solution, as a state. -/
theorem rate_is {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) {s : ℝ} (h : 0 < s) :
    pack (rate w ε φ s) = -((I * ε : ℂ) • (pack (wave w ε φ s) + pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)))) := by
  have g := (Trial.runs (w := w) hε hφ cφ).good h
  have sm : ContDiff ℝ 0 (wave w ε φ s) := (dress_smooth (m := 2) w.smooth ε _ _ _ hφ).of_le (by norm_num)
  have ct : Continuous (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) :=
    ((continuous_ofReal.comp (continuous_const.mul w.smooth.continuous)).smul sm.continuous).add (continuous_const.smul (w.H.continuous.comp sm.continuous))
  have cs : HasCompactSupport (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) := bounded cφ fun x hx => by
    simp only [Trial.lift, (out hε hφ hx s).1, map_zero, smul_zero, add_zero]
  ext x; rw [g.2.2.1, neg_at, smul_at, add_at, g.2.1, pack_at ct cs]; rfl

/-- **For every solution everything settles.** The share of each state φ, in which
    the waves have fixed amplitudes and the matter turns with the one time, has a
    limit. -/
theorem settles (T : Thins w D d p m) {Ψ Ψ' : ℝ → Shape n → V} (sol : Solves w D Ψ Ψ') {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) :
    ∃ L, Tendsto (fun s => inner ℂ (pack (wave w ε φ s)) (grown w ε Ψ Ψ' s)) atTop (𝓝 L) := by
  have k0 := w.k0
  have q1 := w.q1
  have q0 : 0 ≤ w.q := by linarith
  have A0 : 0 ≤ (d + w.q / 2 * (w.q / 2 + 1)) / w.k := by have := T.d0; positivity
  obtain ⟨B, B0, hB⟩ := miss_small (w := w) hε hφ cφ T.waves
  have R1 := Equation.runs T.cont sol
  have R2 := Trial.runs (w := w) hε hφ cφ
  have ha := fun s (hs : 1 ≤ s) => rest_small T.cont T.d0 T.small T.matter T.two sol hs
  obtain ⟨L, hL⟩ := Holds.meets R1 R2 T.one A0 B0 ha hB
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (Holds.dip_small w)
  obtain ⟨M, M0, hM⟩ := Holds.top R1 T.one A0 le_rfl (fun s h => by rw [add_zero]; exact ha s h) (le_max_right S₀ 1) fun s h => hS s ((le_max_left _ _).trans h)
  have z : Tendsto (fun s => inner ℂ (pack (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) (pack (amp w Ψ s))) atTop (𝓝 0) := by
    have t := ((lift_dies (w := w) hε hφ cφ).norm).mul_const M
    rw [norm_zero, zero_mul] at t
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop (max S₀ 1)] with s h
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM s h) (norm_nonneg _))
  refine ⟨1 / 2 * (I * ε * L - 0), (((hL.const_mul (I * ε : ℂ)).sub z).const_mul (1 / 2 : ℂ)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with s h
  have ee : (I * ε : ℂ) * (I * ε) = -1 := unit hε
  have e := rate_is (w := w) hε hφ cφ h
  simp only [Holds.share, Stays.cross, grown, half]
  rw [e, inner_neg_left, inner_smul_left, inner_add_left, inner_smul_right, inner_add_right, inner_smul_right, map_mul, conj_I, conj_ofReal]
  linear_combination (1 / 2 : ℂ) * (inner ℂ (pack (wave w ε φ s)) (pack (amp w Ψ s)) + inner ℂ (pack (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) (pack (amp w Ψ s))) * (-ee)

/-- The states that are smooth enough. -/
def fine (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Submodule ℂ (States n V) where
  carrier := {f | ContDiff ℝ 2 fun x => f x}
  add_mem' {f g} ha hb := by rw [Set.mem_setOf_eq] at ha hb ⊢; exact ha.add hb
  zero_mem' := by rw [Set.mem_setOf_eq]; exact contDiff_const (c := (0 : V))
  smul_mem' c f hf := by rw [Set.mem_setOf_eq] at hf ⊢; exact hf.const_smul c

omit [CompleteSpace V] in
theorem pack_self (f : States n V) : pack (fun x => f x) = f := by ext x; exact pack_at f.2.1 f.2.2 x

/-- The trial solution depends on φ in a linear way. -/
theorem wave_linear {ε : ℝ} (hε : ε * ε = 1) (f g : fine n V) (c : ℂ) {s : ℝ} (h : 0 < s) :
    pack (wave w ε (fun x => (f.1 + c • g.1) x) s) = pack (wave w ε (fun x => f.1 x) s) + c • pack (wave w ε (fun x => g.1 x) s) := by
  have r := fun k : fine n V => ((Trial.runs (w := w) hε k.2 k.1.2.2).good h).2.1
  ext x
  have r1 : pack (wave w ε (fun x => (f.1 + c • g.1) x) s) x = wave w ε (fun x => (f.1 + c • g.1) x) s x := r (f + c • g) x
  rw [add_at, smul_at, r1, r f x, r g x]
  simp only [wave, dress, add_at, smul_at, map_add, map_smul]
  module

/-- **Every solution has a final state.** It is a bounded linear form g on the
    states: with g one finds the final share of each state φ. So the
    distribution of the amplitudes of the waves is fixed in the end, and all that
    is left is matter that turns with the one time. -/
theorem final (T : Thins w D d p m) {Ψ Ψ' : ℝ → Shape n → V} (sol : Solves w D Ψ Ψ') {ε : ℝ} (hε : ε * ε = 1) :
    ∃ g : States n V →L[ℂ] ℂ, ∀ φ : Shape n → V, ContDiff ℝ 2 φ → HasCompactSupport φ →
      Tendsto (fun s => inner ℂ (grown w ε Ψ Ψ' s) (pack (wave w ε φ s))) atTop (𝓝 (g (pack φ))) := by
  have k0 := w.k0
  have q1 := w.q1
  have q0 : 0 ≤ w.q := by linarith
  have A0 : 0 ≤ (d + w.q / 2 * (w.q / 2 + 1)) / w.k := by have := T.d0; positivity
  have R1 := Equation.runs T.cont sol
  have ha := fun s (hs : 1 ≤ s) => rest_small T.cont T.d0 T.small T.matter T.two sol hs
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (Holds.dip_small w)
  have S1 := le_max_right S₀ 1
  have hdip : ∀ s, max S₀ 1 ≤ s → Holds.dip w s ≤ 1 / 2 := fun s h => hS s ((le_max_left _ _).trans h)
  obtain ⟨M, M0, hM⟩ := Holds.top R1 T.one A0 le_rfl (fun s h => by rw [add_zero]; exact ha s h) S1 hdip
  obtain ⟨N, N0, hN⟩ : ∃ N, 0 ≤ N ∧ ∀ s, max S₀ 1 ≤ s → ‖pack (mom w Ψ Ψ' s)‖ ≤ N := by
    refine ⟨_, Real.sqrt_nonneg _ |>.trans (Holds.bound R1 T.one A0 le_rfl (fun s h => by rw [add_zero]; exact ha s h) S1 hdip le_rfl), fun s h => ?_⟩
    have b := Holds.bound R1 T.one A0 le_rfl (fun s h => by rw [add_zero]; exact ha s h) S1 hdip h
    refine le_trans (Real.le_sqrt_of_sq_le ?_) b
    have := Holds.size_low R1 (by linarith : 0 < s) (hdip s h)
    nlinarith [sq_nonneg ‖pack (amp w Ψ s)‖]
  have hG : ∀ s, max S₀ 1 ≤ s → ‖grown w ε Ψ Ψ' s‖ ≤ M + N := fun s h => by
    rw [grown, half, norm_smul]
    have h1 := norm_add_le (pack (amp w Ψ s)) ((I * ε : ℂ) • pack (mom w Ψ Ψ' s))
    rw [norm_smul, norm_sign hε, one_mul] at h1
    have h2 := hM s h
    have h3 := hN s h
    norm_num; linarith
  have lim : ∀ f : fine n V, ∃ L, Tendsto (fun s => inner ℂ (grown w ε Ψ Ψ' s) (pack (wave w ε (fun x => f.1 x) s))) atTop (𝓝 L) := fun f => by
    obtain ⟨L, hL⟩ := settles T sol hε f.2 f.1.2.2
    exact ⟨_, ((continuous_conj.tendsto L).comp hL).congr fun s => inner_conj_symm _ _⟩
  choose G hG' using lim
  have line : ∀ (f g : fine n V) (c : ℂ), G (f + c • g) = G f + c * G g := fun f g c => by
    refine tendsto_nhds_unique (hG' (f + c • g)) (((hG' f).add ((hG' g).const_mul c)).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with s h
    have := wave_linear (w := w) hε f g c h
    show _ = inner ℂ _ (pack (wave w ε (fun x => (f.1 + c • g.1) x) s))
    rw [this, inner_add_right, inner_smul_right]
  have G0 : G 0 = 0 := by have := line 0 0 1; simp only [smul_zero, add_zero, one_mul] at this; simpa using this
  have small : ∀ f : fine n V, ‖G f‖ ≤ (M + N) * ‖f‖ := fun f => by
    refine le_of_tendsto (hG' f).norm ?_
    filter_upwards [eventually_ge_atTop (max S₀ 1)] with s h
    refine (norm_inner_le_norm _ _).trans ?_
    rw [size_wave (w := w) hε f.2 f.1.2.2 (by linarith : 0 < s), pack_self]
    exact mul_le_mul_of_nonneg_right (hG s h) (norm_nonneg _)
  let F : fine n V →ₗ[ℂ] ℂ :=
    { toFun := G
      map_add' := fun f g => by have := line f g 1; rwa [one_smul, one_mul] at this
      map_smul' := fun c f => by have := line 0 f c; rwa [zero_add, G0, zero_add] at this }
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (fine n V) (F.mkContinuous (M + N) small)
  refine ⟨g, fun φ hφ cφ => ?_⟩
  have e : ∀ x, pack φ x = φ x := pack_at hφ.continuous cφ
  have e' : (fun x => pack φ x) = φ := funext e
  let f : fine n V := ⟨pack φ, by show ContDiff ℝ 2 fun x => pack φ x; rwa [e']⟩
  have := hG' f
  have v : g (pack φ) = G f := hg f
  rw [v]
  simp only [f, e'] at this
  exact this

/-- **The final state is not empty.** Take a solution that starts like the trial
    solution of φ at a large size a. In its final state g the share of φ differs
    from the full weight of φ by at most B a^(1-m). -/
theorem kept (T : Thins w D d p m) {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) :
    ∃ S B : ℝ, 1 ≤ S ∧ ∀ Ψ Ψ' : ℝ → Shape n → V, Solves w D Ψ Ψ' → ∀ a, S ≤ a → (∀ x, amp w Ψ a x = wave w ε φ a x) → (∀ x, mom w Ψ Ψ' a x = rate w ε φ a x) →
      ∀ z : ℂ, Tendsto (fun s => inner ℂ (grown w ε Ψ Ψ' s) (pack (wave w ε φ s))) atTop (𝓝 z) → ‖z - (‖pack φ‖ ^ 2 : ℝ)‖ ≤ B * a ^ (1 - m) := by
  obtain ⟨S, B, S1, h⟩ := follows T hε hφ cφ
  refine ⟨S, B * ‖pack φ‖, S1, fun Ψ Ψ' sol a ha h1 h2 z hz => ?_⟩
  have ee : (I * ε : ℂ) * (I * ε) = -1 := unit hε
  have t : Tendsto (fun s => (B * a ^ (1 - m) + 1 / 2 * ‖pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))‖) * ‖pack φ‖) atTop (𝓝 (B * a ^ (1 - m) * ‖pack φ‖)) := by
    have := ((((lift_dies (w := w) hε hφ cφ).norm).const_mul (1 / 2)).const_add (B * a ^ (1 - m))).mul_const ‖pack φ‖
    rwa [norm_zero, mul_zero, add_zero] at this
  have b : ‖z - (‖pack φ‖ ^ 2 : ℝ)‖ ≤ B * a ^ (1 - m) * ‖pack φ‖ := by
    refine le_of_tendsto_of_tendsto (hz.sub_const _).norm t ?_
    filter_upwards [eventually_ge_atTop a] with s hs
    have s0 : 0 < s := by linarith
    obtain ⟨g1, g2⟩ := h Ψ Ψ' sol a s ha hs h1 h2
    have r := rate_is (w := w) hε hφ cφ s0
    set W := pack (wave w ε φ s) with hW
    set l := pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) with hl
    have nW : ‖W‖ = ‖pack φ‖ := size_wave (w := w) hε hφ cφ s0
    have eq : grown w ε Ψ Ψ' s - W = (1 / 2 : ℂ) • ((pack (amp w Ψ s) - W) + (I * ε : ℂ) • (pack (mom w Ψ Ψ' s) - pack (rate w ε φ s)) + l) := by
      rw [grown, half, r]
      linear_combination (norm := module) (-(1 / 2 : ℂ) * ee) • (W + l)
    have n1 : ‖grown w ε Ψ Ψ' s - W‖ ≤ B * a ^ (1 - m) + 1 / 2 * ‖l‖ := by
      rw [eq, norm_smul]
      have := norm_add₃_le (a := pack (amp w Ψ s) - W) (b := (I * ε : ℂ) • (pack (mom w Ψ Ψ' s) - pack (rate w ε φ s))) (c := l)
      rw [norm_smul, norm_sign hε, one_mul] at this
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h2]; linarith
    have eq2 : inner ℂ (grown w ε Ψ Ψ' s) W - ((‖pack φ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (grown w ε Ψ Ψ' s - W) W := by
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, nW]; push_cast; rfl
    rw [eq2]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [nW]
    exact mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
  calc _ ≤ _ := b
    _ = _ := by ring

#print axioms size_wave
#print axioms stays
#print axioms follows
#print axioms settles
#print axioms final
#print axioms kept
end Lasts
