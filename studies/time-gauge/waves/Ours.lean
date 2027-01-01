import Lasts
import Whole
import Shapes

/- A universe like ours: empty space with positive energy, matter at rest,
   radiation, a quantum field and gravitational waves. -/
namespace Ours
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Equation Lasts

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The world: the energy of empty space is k² s², that of matter at rest M, and
    the field has the mass m. The waves have the energy s^(2/3) U. -/
noncomputable def ours {k low : ℝ} (M m : ℝ) (k0 : 0 < k) (low0 : 0 ≤ low) {U : Shape n → ℝ} (hU : ContDiff ℝ 2 U) (above : ∀ x, -low ≤ U x) : World n (Modes.States ι) where
  k := k
  q := 1
  r := 2 / 3
  c := 4 / 9
  low := low
  U := U
  H := Modes.calm m + ((M : ℝ) : ℂ) • 1
  k0 := k0
  r0 := by norm_num
  c0 := by norm_num
  fast := by norm_num
  slow := by norm_num
  low0 := low0
  smooth := hU
  above := above
  sym := Modes.add_sym (Modes.calm_sym m) (Modes.smul_sym Modes.one_sym M)

/-- What thins out: the momenta κ of the field, radiation, and any effect G of
    the waves on the momenta. -/
noncomputable def other (m : ℝ) (κ : ι → ℝ) (R : ℝ) (G : ℝ → Shape n → Modes.States ι →L[ℂ] Modes.States ι) (s : ℝ) (x : Shape n) : Modes.States ι →L[ℂ] Modes.States ι :=
  Modes.energy m κ s - Modes.calm m + ((R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • 1 + G s x

variable {k low M m R g : ℝ} {k0 : 0 < k} {low0 : 0 ≤ low} {U : Shape n → ℝ} {hU : ContDiff ℝ 2 U} {above : ∀ x, -low ≤ U x} {κ : ι → ℝ}
  {G : ℝ → Shape n → Modes.States ι →L[ℂ] Modes.States ι} {Ψ Ψ' : ℝ → Shape n → Modes.States ι}

/-- **The constraint in plain form.** -/
theorem reads (a : Solves (ours (ι := ι) M m k0 low0 hU above) (other m κ R G) Ψ Ψ') {s : ℝ} (h : 0 < s) (x : Shape n) :
    HasDerivAt (fun s => Ψ' s x) (-((((k * s) ^ 2 + M + R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • Ψ s x + ((4 / 9 * s ^ (-2 : ℝ) : ℝ) : ℂ) • kin (Ψ s) x +
      ((s ^ (2 / 3 : ℝ) * U x : ℝ) : ℂ) • Ψ s x + Modes.energy m κ s (Ψ s x) + G s x (Ψ s x))) s := by
  refine (a.d2 s h x).congr_deriv ?_
  simp only [ours, other, Real.rpow_one, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  push_cast
  module

theorem energy_cont : ContinuousOn (fun s => (Modes.energy m κ s : Modes.States ι →L[ℂ] Modes.States ι)) (Set.Ioi 0) := by
  have mc : ∀ j, ContinuousOn (fun s => Modes.mom (κ j) s) (Set.Ioi 0) := fun j => continuousOn_const.mul pw
  refine continuousOn_finset_sum _ fun j _ => ((continuousOn_const.add ((continuous_ofReal.comp_continuousOn (mc j)).smul continuousOn_const)).add
    ((continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add ((mc j).pow 2)))).smul continuousOn_const))

theorem thins (m0 : 0 ≤ m) (g0 : 0 ≤ g) (cG : ContinuousOn (fun p : ℝ × Shape n => G p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (hG : ∀ s, 1 ≤ s → ∀ x, ‖G s x‖ ≤ g * s ^ (-(2 / 3) : ℝ)) :
    Thins (ours (ι := ι) M m k0 low0 hU above) (other m κ R G) (∑ j, 2 * |κ j| + |R| + g) (2 / 3) (5 / 3) where
  cont := by
    have f : ContinuousOn (Prod.fst : ℝ × Shape n → ℝ) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst
    have t : Set.MapsTo (Prod.fst : ℝ × Shape n → ℝ) (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0) := fun _ h => h.1
    have r : ContinuousOn (fun p : ℝ × Shape n => ((R * p.1 ^ (-(2 / 3) : ℝ) : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := pull (continuousOn_const.mul pw)
    exact (((energy_cont.comp f t).sub continuousOn_const).add (r.smul continuousOn_const)).add cG
  d0 := by positivity
  small s h x := by
    have p := Real.rpow_nonneg (by linarith : 0 ≤ s) (-(2 / 3))
    have o : ‖(1 : Modes.States ι →L[ℂ] Modes.States ι)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have r : ‖((R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • (1 : Modes.States ι →L[ℂ] Modes.States ι)‖ ≤ |R| * s ^ (-(2 / 3) : ℝ) := by
      rw [norm_smul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg p]
      exact mul_le_of_le_one_right (by positivity) o
    rw [add_mul, add_mul]
    exact norm_add₃_le.trans (add_le_add (add_le_add (Modes.near_calm m0 κ h) r) (hG s h x))
  one := by norm_num
  waves := by simp only [ours]; norm_num
  matter := by simp only [ours]; norm_num

/-- **A universe like ours, with gravitational waves.** If a solution looks at a
    large size a like the trial solution, in which each amplitude of the waves is
    fixed and the matter turns with the time log s / (2k), then it does so for
    ever, up to an error of at most B a^(-2/3). -/
theorem follows (m0 : 0 ≤ m) (g0 : 0 ≤ g) (cG : ContinuousOn (fun p : ℝ × Shape n => G p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (hG : ∀ s, 1 ≤ s → ∀ x, ‖G s x‖ ≤ g * s ^ (-(2 / 3) : ℝ))
    {φ : Shape n → Modes.States ι} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) :
    let w := ours (ι := ι) M m k0 low0 hU above
    ∃ S B : ℝ, 1 ≤ S ∧ ∀ Ψ Ψ' : ℝ → Shape n → Modes.States ι, Solves w (other m κ R G) Ψ Ψ' → ∀ a t, S ≤ a → a ≤ t →
      (∀ x, amp w Ψ a x = wave w 1 φ a x) → (∀ x, mom w Ψ Ψ' a x = rate w 1 φ a x) →
        ‖pack (amp w Ψ t) - pack (wave w 1 φ t)‖ ≤ B * a ^ (-(2 / 3) : ℝ) ∧ ‖pack (mom w Ψ Ψ' t) - pack (rate w 1 φ t)‖ ≤ B * a ^ (-(2 / 3) : ℝ) := by
  have := Lasts.follows (thins (k0 := k0) (low0 := low0) (hU := hU) (above := above) (M := M) (R := R) (κ := κ) m0 g0 cG hG) (ε := 1) (by norm_num) hφ cφ
  simpa only [show (1 - 5 / 3 : ℝ) = -(2 / 3) by norm_num] using this

/-- **Every solution has a final state**, with fixed waves and one time. -/
theorem final (m0 : 0 ≤ m) (g0 : 0 ≤ g) (cG : ContinuousOn (fun p : ℝ × Shape n => G p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (hG : ∀ s, 1 ≤ s → ∀ x, ‖G s x‖ ≤ g * s ^ (-(2 / 3) : ℝ))
    (a : Solves (ours (ι := ι) M m k0 low0 hU above) (other m κ R G) Ψ Ψ') {ε : ℝ} (hε : ε * ε = 1) :
    let w := ours (ι := ι) M m k0 low0 hU above
    ∃ e : States n (Modes.States ι) →L[ℂ] ℂ, ∀ φ : Shape n → Modes.States ι, ContDiff ℝ 2 φ → HasCompactSupport φ →
      Tendsto (fun s => inner ℂ (grown w ε Ψ Ψ' s) (pack (wave w ε φ s))) atTop (𝓝 (e (pack φ))) :=
  Lasts.final (thins m0 g0 cG hG) a hε

/-- A constant energy adds only a phase. -/
theorem turn_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (H : E →L[ℂ] E) (M t : ℝ) (u : E) :
    turn (H + ((M : ℝ) : ℂ) • 1) t u = exp (-(I * (M * t : ℝ))) • turn H t u := by
  let y : ℝ → E := fun s => exp (I * (M * s : ℝ)) • turn (H + ((M : ℝ) : ℂ) • 1) s u
  have dy : ∀ s, HasDerivAt y (-(I • H (y s))) s := fun s => by
    have p : HasDerivAt (fun s : ℝ => exp (I * (M * s : ℝ))) (exp (I * (M * s : ℝ)) * (I * (M * 1 : ℝ))) s := (((hasDerivAt_id s).const_mul M).ofReal_comp.const_mul I).cexp
    refine (p.smul (schroedinger (H + ((M : ℝ) : ℂ) • 1) u s)).congr_deriv ?_
    simp only [y, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_smul]
    push_cast; module
  have d : ∀ s, HasDerivAt (fun s => turn H (-s) (y s)) 0 s := fun s => by
    have k := seen H (dy s) (hasDerivAt_neg s)
    refine k.congr_deriv ?_
    have : -(I • H (y s)) - (I * ((-1 : ℝ) : ℂ)) • H (y s) = 0 := by push_cast; module
    rw [this, map_zero]
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  have y0 : y 0 = u := by simp only [y, mul_zero, ofReal_zero, exp_zero, one_smul, turn_zero]; rfl
  simp only [neg_zero, y0, turn_zero] at c
  have k := turn_back H t (y t)
  rw [c] at k
  have e : exp (-(I * (M * t : ℝ))) * exp (I * (M * t : ℝ)) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  calc _ = exp (-(I * (M * t : ℝ))) • y t := by simp only [y]; rw [smul_smul, e, one_smul]
    _ = _ := by rw [← k]; rfl

theorem mean_shift {A H : Modes.States ι →L[ℂ] Modes.States ι} (M t : ℝ) (u : Modes.States ι) :
    Modes.mean A (turn (H + ((M : ℝ) : ℂ) • 1) t u) = Modes.mean A (turn H t u) := by
  have n : ‖exp (-(I * (M * t : ℝ)))‖ = 1 := by
    rw [show -(I * ((M * t : ℝ) : ℂ)) = ((-(M * t) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [turn_shift, Whole.mean_smul, n, one_pow, one_mul]

/-- **One clock for all amplitudes of the waves.** In the trial solution the
    weight of each amplitude x stays the same. At each x the share of the pair j
    swings with the same time log s / (2k), and so for ever. -/
theorem one_clock (φ : Shape n → Modes.States ι) (j : ι) (s : ℝ) (x : Shape n) :
    let w := ours (ι := ι) M m k0 low0 hU above
    ‖wave w 1 φ s x‖ = ‖φ x‖ ∧ Modes.mean (Modes.share j) (wave w 1 φ s x) =
      Modes.mean (Modes.share j) (φ x) * Real.cos (2 * m * (Real.log s / (2 * k))) + Modes.mean (Modes.flow j) (φ x) * Real.sin (2 * m * (Real.log s / (2 * k))) := by
  intro w
  refine ⟨norm_dress w.sym _ _ _ _ _ x, ?_⟩
  have t : Clock.time w.k w.q s = Real.log s / (2 * k) := if_pos rfl
  rw [wave, dress, Whole.mean_smul, phase_one, one_pow, one_mul, one_mul, t, show w.H = Modes.calm m + ((M : ℝ) : ℂ) • 1 from rfl, mean_shift, Modes.swing]

/-- **Exact gravitational waves of the full theory.** The results hold for the
    curvature of each homogeneous space of `Shapes`, the closed one included. -/
theorem exact_waves {a b c l : ℝ} (h : (a, b, c) ∈ Shapes.kinds) (l0 : 0 ≤ l) : ContDiff ℝ 2 (fun x => l * Shapes.bent a b c x) ∧ ∀ x, -(l * (5 / 2)) ≤ l * Shapes.bent a b c x :=
  ⟨contDiff_const.mul (Shapes.smooth a b c), fun x => by have := mul_le_mul_of_nonneg_left (Shapes.above h x).1 l0; linarith⟩

#print axioms reads
#print axioms thins
#print axioms follows
#print axioms final
#print axioms turn_shift
#print axioms one_clock
#print axioms exact_waves
end Ours
