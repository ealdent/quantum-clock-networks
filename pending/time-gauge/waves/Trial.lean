import Runs
import Fixed
import Clock

/- The trial solution: waves with a fixed amplitude, and matter that turns with
   one time for all amplitudes. It misses the constraint by something that adds
   up to a finite amount. -/
namespace Trial
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (w : World n V)

/-- The common phase, and the phase that depends on the amplitude of the waves. -/
noncomputable def phase (s : ℝ) : ℝ := w.k * s ^ (w.q + 1) / (w.q + 1)
noncomputable def bend (s : ℝ) : ℝ := s ^ (w.r + 1 - w.q) / (2 * w.k * (w.r + 1 - w.q))

/-- The trial solution made of the state φ. -/
noncomputable def wave (ε : ℝ) (φ : Shape n → V) (s : ℝ) : Shape n → V := dress w.U w.H ε (phase w s) (bend w s) (Clock.time w.k w.q s) φ

/-- The energies a U + b H. -/
noncomputable def lift (a b : ℝ) (f : Shape n → V) (x : Shape n) : V := ((a * w.U x : ℝ) : ℂ) • f x + ((b : ℝ) : ℂ) • w.H (f x)

/-- The rate of the trial solution, and what it misses. -/
noncomputable def rate (ε : ℝ) (φ : Shape n → V) (s : ℝ) (x : Shape n) : V := -((I * ε) • (wave w ε φ s x + lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s) x))
noncomputable def miss (ε : ℝ) (φ : Shape n → V) (s : ℝ) (x : Shape n) : V :=
  lift w (w.b₂ s / 2) (w.b₃ s / 2) (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) x +
    (I * ε) • lift w ((w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s) (-2 * w.q * w.b₃ s / s / 2 / w.pace s) (wave w ε φ s) x - ((w.b₁ s : ℝ) : ℂ) • kin (wave w ε φ s) x

variable {w} {ε : ℝ} {φ : Shape n → V}

theorem fall {C p s : ℝ} (h : 0 < s) : HasDerivAt (fun s : ℝ => C * s ^ p) (p * (C * s ^ p) / s) s := by
  refine ((power p h).const_mul C).congr_deriv ?_
  rw [Real.rpow_sub h, Real.rpow_one]; ring

theorem pace_pos {s : ℝ} (h : 0 < s) : 0 < w.pace s := mul_pos w.k0 (Real.rpow_pos_of_pos h _)

theorem phase_deriv {s : ℝ} (h : 0 < s) : HasDerivAt (phase w) (w.pace s) s := by
  have q1 := w.q1
  refine (((power (w.q + 1) h).const_mul w.k).div_const (w.q + 1)).congr_deriv ?_
  have : w.q + 1 ≠ 0 := by linarith
  simp only [World.pace]; rw [add_sub_cancel_right]; field_simp

theorem bend_deriv {s : ℝ} (h : 0 < s) : HasDerivAt (bend w) (w.pace s * (w.b₂ s / 2)) s := by
  have k0 := w.k0
  have p : w.r + 1 - w.q ≠ 0 := by have := w.slow; linarith
  refine ((power (w.r + 1 - w.q) h).div_const (2 * w.k * (w.r + 1 - w.q))).congr_deriv ?_
  have : s ^ (w.r + 1 - w.q - 1) = s ^ w.q * s ^ (w.r - 2 * w.q) := by rw [← Real.rpow_add h]; ring_nf
  simp only [World.pace, World.b₂]; rw [this]; field_simp

theorem time_deriv {s : ℝ} (h : 0 < s) : HasDerivAt (Clock.time w.k w.q) (w.pace s * (w.b₃ s / 2)) s := by
  have k0 := w.k0
  refine (Clock.time_deriv k0 h).congr_deriv ?_
  have : s ^ (-w.q) = s ^ w.q * s ^ (-2 * w.q) := by rw [← Real.rpow_add h]; ring_nf
  simp only [World.pace, World.b₃]; rw [this]; field_simp

/-- How the trial solution changes. -/
theorem wave_deriv [CompleteSpace V] {s : ℝ} (h : 0 < s) (x : Shape n) : HasDerivAt (fun s => wave w ε φ s x) (((w.pace s : ℝ) : ℂ) • rate w ε φ s x) s := by
  have a : HasDerivAt (fun s => exp (-(I * ε * (phase w s + bend w s * w.U x : ℝ)))) (exp (-(I * ε * (phase w s + bend w s * w.U x : ℝ))) * -(I * ε * (w.pace s + w.pace s * (w.b₂ s / 2) * w.U x : ℝ))) s :=
    ((((phase_deriv h).add ((bend_deriv h).mul_const (w.U x))).ofReal_comp.const_mul (I * ε)).neg).cexp
  have b := (schroedinger w.H (φ x) (ε * Clock.time w.k w.q s)).scomp s ((time_deriv h).const_mul ε)
  refine (a.smul b).congr_deriv ?_
  simp only [rate, lift, wave, dress, Function.comp, map_smul]
  rw [← coe_smul]
  push_cast
  module

theorem lift_deriv {f : ℝ → Shape n → V} {f' : V} {a b : ℝ → ℝ} {a' b' s : ℝ} {x : Shape n} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hf : HasDerivAt (fun s => f s x) f' s) :
    HasDerivAt (fun s => lift w (a s) (b s) (f s) x) (lift w a' b' (f s) x + (((a s * w.U x : ℝ) : ℂ) • f' + ((b s : ℝ) : ℂ) • w.H f')) s := by
  have h1 := (ha.mul_const (w.U x)).ofReal_comp.smul hf
  have h2 := hb.ofReal_comp.smul (applied (hasDerivAt_const s w.H) hf)
  refine (h1.add h2).congr_deriv ?_
  simp only [lift, ContinuousLinearMap.zero_apply, zero_add]
  abel

/-- **It obeys the constraint up to what it misses.** -/
theorem rate_deriv [CompleteSpace V] (hε : ε * ε = 1) {s : ℝ} (h : 0 < s) (x : Shape n) :
    HasDerivAt (fun s => rate w ε φ s x) (-(((w.pace s : ℝ) : ℂ) • (wave w ε φ s x + w.push (wave w ε φ) s x + miss w ε φ s x))) s := by
  have d2 : HasDerivAt w.b₂ ((w.r - 2 * w.q) * w.b₂ s / s) s := fall h
  have d3 : HasDerivAt w.b₃ (-2 * w.q * w.b₃ s / s) s := fall h
  have dw := wave_deriv (w := w) (ε := ε) (φ := φ) h x
  have d := ((dw.add (lift_deriv (w := w) (f := wave w ε φ) (d2.div_const 2) (d3.div_const 2) dw)).const_smul (I * ε : ℂ)).neg
  refine d.congr_deriv ?_
  have p : ((w.pace s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pace_pos h).ne'
  have ee : (I * ε : ℂ) * (I * ε) = -1 := unit hε
  have c1 : ((w.pace s : ℝ) : ℂ) * (((w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s : ℝ) : ℂ) = (((w.r - 2 * w.q) * w.b₂ s / s / 2 : ℝ) : ℂ) := by push_cast; field_simp
  have c2 : ((w.pace s : ℝ) : ℂ) * ((-2 * w.q * w.b₃ s / s / 2 / w.pace s : ℝ) : ℂ) = ((-2 * w.q * w.b₃ s / s / 2 : ℝ) : ℂ) := by push_cast; field_simp
  simp only [rate, miss, lift, World.push, map_add, map_smul, map_neg] at *
  generalize (((w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s : ℝ)) = A at c1 ⊢
  generalize ((-2 * w.q * w.b₃ s / s / 2 / w.pace s : ℝ)) = B at c2 ⊢
  generalize ((w.r - 2 * w.q) * w.b₂ s / s / 2 : ℝ) = A' at c1 ⊢
  generalize (-2 * w.q * w.b₃ s / s / 2 : ℝ) = B' at c2 ⊢
  generalize wave w ε φ s x = X
  generalize kin (wave w ε φ s) x = Y
  push_cast
  linear_combination (norm := module) ee • (((w.pace s : ℝ) : ℂ) • (X + ((w.b₂ s : ℂ) * w.U x) • X + (w.b₃ s : ℂ) • w.H X +
    (((w.b₂ s : ℂ) / 2 * w.U x) • (((w.b₂ s : ℂ) / 2 * w.U x) • X + ((w.b₃ s : ℂ) / 2) • w.H X) + ((w.b₃ s : ℂ) / 2) • (((w.b₂ s : ℂ) / 2 * w.U x) • w.H X + ((w.b₃ s : ℂ) / 2) • w.H (w.H X))))) +
    (I * ε * w.U x : ℂ) • c1 • X + (I * ε : ℂ) • c2 • w.H X

/-! ## It is a solution with a disturbance -/

theorem dressed_cont [CompleteSpace V] {f : ℝ → Shape n → V} (hf : ContinuousOn (fun p : ℝ × Shape n => f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × Shape n => dress w.U w.H ε (phase w p.1) (bend w p.1) (Clock.time w.k w.q p.1) (f p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have c1 : ContinuousOn (fun p : ℝ × Shape n => phase w p.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    ContinuousOn.comp (f := Prod.fst) (t := Set.Ioi 0) (fun s h => (phase_deriv h).continuousAt.continuousWithinAt) continuousOn_fst fun _ hp => hp.1
  have c2 : ContinuousOn (fun p : ℝ × Shape n => bend w p.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    ContinuousOn.comp (f := Prod.fst) (t := Set.Ioi 0) (fun s h => (bend_deriv h).continuousAt.continuousWithinAt) continuousOn_fst fun _ hp => hp.1
  have c3 : ContinuousOn (fun p : ℝ × Shape n => Clock.time w.k w.q p.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    ContinuousOn.comp (f := Prod.fst) (t := Set.Ioi 0) (fun s h => (time_deriv h).continuousAt.continuousWithinAt) continuousOn_fst fun _ hp => hp.1
  have cU : ContinuousOn (fun p : ℝ × Shape n => w.U p.2) (Set.Ioi 0 ×ˢ Set.univ) := (w.smooth.continuous.comp continuous_snd).continuousOn
  have e : ContinuousOn (fun p : ℝ × Shape n => exp (-(I * ε * (phase w p.1 + bend w p.1 * w.U p.2 : ℝ)))) (Set.Ioi 0 ×ˢ Set.univ) :=
    ((continuousOn_const.mul (continuous_ofReal.comp_continuousOn (c1.add (c2.mul cU)))).neg).cexp
  have T : Continuous fun t : ℝ => turn w.H t := continuous_iff_continuousAt.mpr fun t => (turns w.H (hasDerivAt_id t)).continuousAt
  exact e.smul ((T.comp_continuousOn (continuousOn_const.mul c3)).clm_apply hf)

theorem lift_cont {a b : ℝ → ℝ} (ha : ContinuousOn a (Set.Ioi 0)) (hb : ContinuousOn b (Set.Ioi 0)) {f : ℝ → Shape n → V} (hf : ContinuousOn (fun p : ℝ × Shape n => f p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × Shape n => lift w (a p.1) (b p.1) (f p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have cU : ContinuousOn (fun p : ℝ × Shape n => ((w.U p.2 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := (continuous_ofReal.comp (w.smooth.continuous.comp continuous_snd)).continuousOn
  have h1 : ContinuousOn (fun p : ℝ × Shape n => ((a p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull ha
  have h2 : ContinuousOn (fun p : ℝ × Shape n => ((b p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull hb
  refine (((h1.mul cU).smul hf).add (h2.smul (w.H.continuous.comp_continuousOn hf))).congr fun p _ => ?_
  simp only [lift]; push_cast; rfl

theorem out (hε : ε * ε = 1) (hφ : ContDiff ℝ 2 φ) {x : Shape n} (hx : x ∉ tsupport φ) (s : ℝ) :
    wave w ε φ s x = 0 ∧ kin (wave w ε φ s) x = 0 ∧ rate w ε φ s x = 0 ∧ miss w ε φ s x = 0 := by
  have w0 : wave w ε φ s x = 0 := dress_zero _ _ _ _ (image_eq_zero_of_notMem_tsupport hx)
  have k0 : kin (wave w ε φ s) x = 0 := by
    simp only [wave]; rw [kin_dress w.smooth hε _ _ _ hφ]; exact dress_zero _ _ _ _ (inside_out hx _ _)
  refine ⟨w0, k0, ?_, ?_⟩
  · simp only [rate, lift, w0, map_zero, smul_zero, add_zero, neg_zero]
  · simp only [miss, lift, w0, k0, map_zero, smul_zero, add_zero, sub_zero]

theorem wave_cont [CompleteSpace V] (hφ : ContDiff ℝ 2 φ) : ContinuousOn (fun p : ℝ × Shape n => wave w ε φ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  dressed_cont (w := w) (ε := ε) (f := fun _ => φ) (hφ.continuous.comp continuous_snd).continuousOn

theorem wave_kin [CompleteSpace V] (hε : ε * ε = 1) (hφ : ContDiff ℝ 2 φ) : ContinuousOn (fun p : ℝ × Shape n => kin (wave w ε φ p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have cb : ContinuousOn (fun p : ℝ × Shape n => ((bend w p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull fun s h => (bend_deriv h).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun p : ℝ × Shape n => inside w.U ε (bend w p.1) φ p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    (((kin_cont hφ).comp continuous_snd).continuousOn.add ((continuousOn_const.mul cb).smul ((side_cont w.smooth hφ).comp continuous_snd).continuousOn)).add
      ((cb.pow 2).smul ((steep_cont w.smooth hφ).comp continuous_snd).continuousOn)
  exact (dressed_cont (w := w) (ε := ε) (f := fun s => inside w.U ε (bend w s) φ) ci).congr fun p _ => by simp only [wave]; rw [kin_dress w.smooth hε _ _ _ hφ]

theorem ch {C p : ℝ} : ContinuousOn (fun s : ℝ => C * s ^ p) (Set.Ioi 0) := continuousOn_const.mul pw
theorem c₁ : ContinuousOn w.b₁ (Set.Ioi 0) := ch
theorem c₂ : ContinuousOn (fun s => w.b₂ s / 2) (Set.Ioi 0) := ContinuousOn.div_const ch 2
theorem c₃ : ContinuousOn (fun s => w.b₃ s / 2) (Set.Ioi 0) := ContinuousOn.div_const ch 2
theorem c₄ {a : ℝ} {b : ℝ → ℝ} (hb : ContinuousOn b (Set.Ioi 0)) : ContinuousOn (fun s => a * b s / s / 2 / w.pace s) (Set.Ioi 0) :=
  (((continuousOn_const.mul hb).div continuousOn_id fun _ h => ne_of_gt h).div_const 2).div ch fun _ h => (pace_pos h).ne'

theorem wave_lift [CompleteSpace V] (hφ : ContDiff ℝ 2 φ) : ContinuousOn (fun p : ℝ × Shape n => lift w (w.b₂ p.1 / 2) (w.b₃ p.1 / 2) (wave w ε φ p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  lift_cont c₂ c₃ (wave_cont hφ)

theorem miss_cont [CompleteSpace V] (hε : ε * ε = 1) (hφ : ContDiff ℝ 2 φ) : ContinuousOn (fun p : ℝ × Shape n => miss w ε φ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have p1 := lift_cont (w := w) (f := fun s => lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) (c₂ (w := w)) (c₃ (w := w)) (wave_lift (w := w) (ε := ε) hφ)
  have p2 := lift_cont (w := w) (c₄ (w := w) (a := w.r - 2 * w.q) (b := w.b₂) ch) (c₄ (w := w) (a := -2 * w.q) (b := w.b₃) ch) (wave_cont (w := w) (ε := ε) hφ)
  have p3 : ContinuousOn (fun p : ℝ × Shape n => ((w.b₁ p.1 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull c₁
  exact (p1.add (p2.const_smul (I * ε : ℂ))).sub (p3.smul (wave_kin hε hφ))

/-- **The trial solution is a solution with the disturbance `miss`.** -/
theorem runs [CompleteSpace V] (hε : ε * ε = 1) (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) : w.Runs (wave w ε φ) (rate w ε φ) (miss w ε φ) where
  smooth _ _ := dress_smooth (m := 2) w.smooth ε _ _ _ hφ
  cf := wave_cont hφ
  ck := wave_kin hε hφ
  cv := (((wave_cont hφ).add (wave_lift hφ)).const_smul (I * ε : ℂ)).neg
  cr := miss_cont hε hφ
  near _ _ _ := ⟨tsupport φ, cφ, fun s _ _ hx => out hε hφ hx s⟩
  df _ h x := wave_deriv h x
  dv _ h x := rate_deriv hε h x

/-! ## What it misses adds up to something finite -/

theorem norm_lift {a b u : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {f : Shape n → V} {x : Shape n} (hu : |w.U x| ≤ u) : ‖lift w a b f x‖ ≤ (a * u + b * ‖w.H‖) * ‖f x‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_of_nonneg b0, Real.norm_eq_abs, abs_mul, abs_of_nonneg a0, add_mul, mul_assoc b]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu a0) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (w.H.le_opNorm _) b0)

/-- **The disturbance adds up to something finite.** Times the pace it falls at
    least like s^(-m), for each m up to 3q - 2r. -/
theorem miss_small [CompleteSpace V] (hε : ε * ε = 1) (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) {m : ℝ} (hm : m ≤ 3 * w.q - 2 * w.r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, 1 ≤ s → w.pace s * ‖pack (miss w ε φ s)‖ ≤ B * s ^ (-m) := by
  have k0 := w.k0
  have c0 := w.c0
  have r0 := w.r0
  have q1 := w.q1
  have fast := w.fast
  have slow := w.slow
  have h0 := norm_nonneg w.H
  obtain ⟨u₀, hu₀⟩ := cφ.exists_bound_of_continuousOn w.smooth.continuous.continuousOn
  have hu : ∀ x ∈ tsupport φ, |w.U x| ≤ |u₀| := fun x hx => (hu₀ x hx).trans (le_abs_self _)
  have u0 : 0 ≤ |u₀| := abs_nonneg _
  generalize |u₀| = u at hu u0
  obtain ⟨K, K0, hK⟩ := kin_size (H := w.H) w.sym w.smooth hε hφ cφ
  have pr : 0 < w.r + 1 - w.q := by linarith
  let j := 1 / (2 * w.k * (w.r + 1 - w.q))
  have j0 : 0 ≤ j := by simp only [j]; positivity
  let h := u + ‖w.H‖
  have hh : 0 ≤ h := add_nonneg u0 h0
  let N := ‖pack φ‖
  have N0 : 0 ≤ N := norm_nonneg _
  have q0 : 0 ≤ w.q := by linarith
  refine ⟨h ^ 2 / (4 * w.k ^ 3) * N + w.q * h / w.k ^ 2 * N + w.c / w.k * K * (1 + j) ^ 2, by positivity, fun s hs => ?_⟩
  have s0 : 0 < s := by linarith
  have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
  have pc := pace_pos (w := w) s0
  have hb2 : 0 ≤ w.b₂ s := by have := P (w.r - 2 * w.q); simp only [World.b₂]; positivity
  have hb3 : 0 ≤ w.b₃ s := by have := P (-2 * w.q); simp only [World.b₃]; positivity
  have hb1 : 0 ≤ w.b₁ s := by have := P (-2 * w.q - 2); simp only [World.b₁]; positivity
  have b32 : w.b₃ s ≤ w.b₂ s := mul_le_mul_of_nonneg_left (less hs (by linarith)) (by positivity)
  have R := runs (w := w) hε hφ cφ
  have g := R.good s0
  have sz : ∀ x, ‖wave w ε φ s x‖ = ‖φ x‖ := fun x => norm_dress w.sym _ _ _ _ _ x
  -- the first two parts, one point at a time
  let e₁ := w.b₂ s / 2 * h
  let e₂ := 2 * w.q * w.b₂ s / s / 2 / w.pace s * h
  have a2 : 0 ≤ w.b₂ s / 2 := by linarith
  have a3 : 0 ≤ w.b₃ s / 2 := by linarith
  have pt : ∀ x, ‖miss w ε φ s x + ((w.b₁ s : ℝ) : ℂ) • kin (wave w ε φ s) x‖ ≤ (e₁ ^ 2 + e₂) * ‖φ x‖ := fun x => by
    by_cases hx : x ∈ tsupport φ
    · have ux := hu x hx
      have b₁ : w.b₂ s / 2 * u + w.b₃ s / 2 * ‖w.H‖ ≤ e₁ := by
        have := mul_le_mul_of_nonneg_right (by linarith : w.b₃ s / 2 ≤ w.b₂ s / 2) h0
        simp only [e₁, h]; linarith
      have b₀ : 0 ≤ w.b₂ s / 2 * u + w.b₃ s / 2 * ‖w.H‖ := by positivity
      have n1 : ‖lift w (w.b₂ s / 2) (w.b₃ s / 2) (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) x‖ ≤ e₁ ^ 2 * ‖φ x‖ := by
        have m1 := norm_lift (w := w) a2 a3 (f := wave w ε φ s) ux
        rw [sz] at m1
        have m2 := norm_lift (w := w) a2 a3 (f := lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) ux
        calc _ ≤ _ := m2
          _ ≤ (w.b₂ s / 2 * u + w.b₃ s / 2 * ‖w.H‖) * ((w.b₂ s / 2 * u + w.b₃ s / 2 * ‖w.H‖) * ‖φ x‖) := mul_le_mul_of_nonneg_left m1 b₀
          _ ≤ e₁ * (e₁ * ‖φ x‖) := mul_le_mul b₁ (mul_le_mul_of_nonneg_right b₁ (norm_nonneg _)) (by positivity) (b₀.trans b₁)
          _ = _ := by ring
      have n2 : ‖(I * ε : ℂ) • lift w ((w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s) (-2 * w.q * w.b₃ s / s / 2 / w.pace s) (wave w ε φ s) x‖ ≤ e₂ * ‖φ x‖ := by
        have eq : lift w ((w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s) (-2 * w.q * w.b₃ s / s / 2 / w.pace s) (wave w ε φ s) x =
            -lift w ((2 * w.q - w.r) * w.b₂ s / s / 2 / w.pace s) (2 * w.q * w.b₃ s / s / 2 / w.pace s) (wave w ε φ s) x := by
          simp only [lift]; push_cast; module
        rw [norm_smul, norm_sign hε, one_mul, eq, norm_neg]
        have z1 : 0 ≤ (2 * w.q - w.r) * w.b₂ s / s / 2 / w.pace s := by
          have : 0 ≤ 2 * w.q - w.r := by linarith
          positivity
        have z2 : 0 ≤ 2 * w.q * w.b₃ s / s / 2 / w.pace s := by
          have : 0 ≤ w.q := by linarith
          positivity
        have m1 := norm_lift (w := w) z1 z2 (f := wave w ε φ s) ux
        rw [sz] at m1
        refine m1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have y1 : (2 * w.q - w.r) * w.b₂ s / s / 2 / w.pace s ≤ 2 * w.q * w.b₂ s / s / 2 / w.pace s := by gcongr; linarith
        have y2 : 2 * w.q * w.b₃ s / s / 2 / w.pace s ≤ 2 * w.q * w.b₂ s / s / 2 / w.pace s := by
          have : 0 ≤ 2 * w.q := by linarith
          gcongr
        have := mul_le_mul_of_nonneg_right y1 u0
        have := mul_le_mul_of_nonneg_right y2 h0
        simp only [e₂, h]; linarith
      have : miss w ε φ s x + ((w.b₁ s : ℝ) : ℂ) • kin (wave w ε φ s) x = lift w (w.b₂ s / 2) (w.b₃ s / 2) (lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s)) x +
          (I * ε : ℂ) • lift w ((w.r - 2 * w.q) * w.b₂ s / s / 2 / w.pace s) (-2 * w.q * w.b₃ s / s / 2 / w.pace s) (wave w ε φ s) x := by simp only [miss]; abel
      rw [this, add_mul]
      exact (norm_add_le _ _).trans (add_le_add n1 n2)
    · obtain ⟨-, k, -, m⟩ := out (w := w) hε hφ hx s
      rw [k, m, smul_zero, add_zero, norm_zero, image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero]
  have e2 : 0 ≤ e₂ := by simp only [e₂]; positivity
  have e12 : 0 ≤ e₁ ^ 2 + e₂ := add_nonneg (sq_nonneg _) e2
  have m1 : ‖pack (miss w ε φ s) + ((w.b₁ s : ℝ) : ℂ) • pack (kin (wave w ε φ s))‖ ≤ (e₁ ^ 2 + e₂) * N := by
    have := norm_mono (f := pack (miss w ε φ s) + ((w.b₁ s : ℝ) : ℂ) • pack (kin (wave w ε φ s))) (g := ((e₁ ^ 2 + e₂ : ℝ) : ℂ) • pack φ) fun x => by
      rw [add_at, smul_at, smul_at, g.2.2.2.1, g.2.2.2.2.1, pack_at hφ.continuous cφ, norm_smul, norm_real, Real.norm_of_nonneg e12]
      exact pt x
    rwa [norm_smul, norm_real, Real.norm_of_nonneg e12] at this
  have p0 := P (w.r + 1 - w.q)
  have bd : |bend w s| = j * s ^ (w.r + 1 - w.q) := by
    have : bend w s = j * s ^ (w.r + 1 - w.q) := by simp only [bend, j]; ring
    rw [this, abs_of_nonneg (mul_nonneg j0 p0.le)]
  have m2 : ‖pack (kin (wave w ε φ s))‖ ≤ K * ((1 + j) ^ 2 * (s ^ (w.r + 1 - w.q)) ^ 2) := by
    refine (hK (phase w s) (bend w s) (Clock.time w.k w.q s)).trans (mul_le_mul_of_nonneg_left ?_ K0)
    rw [bd, ← mul_pow]
    have : 1 ≤ s ^ (w.r + 1 - w.q) := Real.one_le_rpow hs pr.le
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have m3 : ‖pack (miss w ε φ s)‖ ≤ (e₁ ^ 2 + e₂) * N + w.b₁ s * (K * ((1 + j) ^ 2 * (s ^ (w.r + 1 - w.q)) ^ 2)) := by
    have : pack (miss w ε φ s) = pack (miss w ε φ s) + ((w.b₁ s : ℝ) : ℂ) • pack (kin (wave w ε φ s)) - ((w.b₁ s : ℝ) : ℂ) • pack (kin (wave w ε φ s)) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add m1 ?_)
    rw [norm_smul, norm_real, Real.norm_of_nonneg hb1]
    exact mul_le_mul_of_nonneg_left m2 hb1
  -- the powers
  have x1 : w.pace s * e₁ ^ 2 = h ^ 2 / (4 * w.k ^ 3) * s ^ (2 * w.r - 3 * w.q) := by
    have : s ^ (2 * w.r - 3 * w.q) = s ^ w.q * (s ^ (w.r - 2 * w.q) * s ^ (w.r - 2 * w.q)) := by rw [← Real.rpow_add s0, ← Real.rpow_add s0]; ring_nf
    simp only [e₁, World.pace, World.b₂]; rw [this]; field_simp; ring
  have x2 : w.pace s * e₂ = w.q * h / w.k ^ 2 * s ^ (w.r - 2 * w.q - 1) := by
    have : s ^ (w.r - 2 * w.q - 1) = s ^ (w.r - 2 * w.q) / s := by rw [Real.rpow_sub_one s0.ne']
    have hp := pc.ne'
    simp only [e₂]; rw [this]; field_simp; simp only [World.b₂]; field_simp
  have x3 : w.pace s * (w.b₁ s * (s ^ (w.r + 1 - w.q)) ^ 2) = w.c / w.k * s ^ (2 * w.r - 3 * w.q) := by
    have : s ^ (2 * w.r - 3 * w.q) = s ^ w.q * (s ^ (-2 * w.q - 2) * (s ^ (w.r + 1 - w.q) * s ^ (w.r + 1 - w.q))) := by
      rw [← Real.rpow_add s0, ← Real.rpow_add s0, ← Real.rpow_add s0]; ring_nf
    simp only [World.pace, World.b₁]; rw [this]; field_simp
  have y1 : s ^ (2 * w.r - 3 * w.q) ≤ s ^ (-m) := less hs (by linarith)
  have y2 : s ^ (w.r - 2 * w.q - 1) ≤ s ^ (-m) := less hs (by linarith)
  have z1 := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ h ^ 2 / (4 * w.k ^ 3) * N)
  have z2 := mul_le_mul_of_nonneg_left y2 (by positivity : 0 ≤ w.q * h / w.k ^ 2 * N)
  have z3 := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ w.c / w.k * K * (1 + j) ^ 2)
  calc _ ≤ w.pace s * ((e₁ ^ 2 + e₂) * N + w.b₁ s * (K * ((1 + j) ^ 2 * (s ^ (w.r + 1 - w.q)) ^ 2))) := mul_le_mul_of_nonneg_left m3 pc.le
    _ = w.pace s * e₁ ^ 2 * N + w.pace s * e₂ * N + w.pace s * (w.b₁ s * (s ^ (w.r + 1 - w.q)) ^ 2) * K * (1 + j) ^ 2 := by ring
    _ ≤ _ := by rw [x1, x2, x3]; linarith

#print axioms wave_deriv
#print axioms rate_deriv
#print axioms runs
#print axioms miss_small
end Trial
