import Frontiers.time_gauge.extensions.Margin

/-! The amplitude correction differs between the three levels.
Only a common multiplier is allowed in a clock fit, so normalize all
amplitudes by the lowest level and calculate the surviving weights. -/
namespace SizeRead
open Complex Filter Topology Never
noncomputable section

def level (e : ℝ) (i : Fin 3) := e * (i.val:ℝ)
def phases (k q e s : ℝ) := fun i => phase k q (level e i) s
def base (k q s : ℝ) := (Real.sqrt (pace k q 0 s) : ℂ)

def ratio (k q E : ℝ) : ℝ :=
  if E = 0 then 1 else if q < 0 then 0 else
    if q = 0 then Real.sqrt (pace k q 0 1) / Real.sqrt (pace k q E 1) else 1

def remaining (k q e : ℝ) (u : Triple) : Triple :=
  fun i => (ratio k q (level e i) : ℂ) * u i

def growing (k q e : ℝ) (u : Triple) (f : ℝ → Triple) :=
  ∀ i, Tendsto (fun s => (Real.sqrt (pace k q (level e i) s) : ℂ) * f s i -
    exp (-(I * phase k q (level e i) s)) * u i) atTop (𝓝 0)

variable {k q e E : ℝ} {u : Triple} {f : ℝ → Triple}

theorem ratio_limit (hk : 0 < k) (he : 0 ≤ E) :
    Tendsto (fun s => Real.sqrt (pace k q 0 s) / Real.sqrt (pace k q E s))
      atTop (𝓝 (ratio k q E)) := by
  by_cases z : E = 0
  · subst E
    rw [ratio,if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact (div_self (Real.sqrt_pos.mpr (pace_pos hk le_rfl hs)).ne').symm
  rw [ratio,if_neg z]
  rcases lt_trichotomy q 0 with a|a|a
  · rw [if_pos a]
    have p : Tendsto (fun s : ℝ => s ^ q) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.mpr a)
    have b (x : ℝ) : Tendsto (fun s => Real.sqrt (pace k q x s)) atTop
        (𝓝 (Real.sqrt (Real.sqrt x))) := by
      simpa only [pace,mul_zero,zero_pow two_ne_zero,zero_add] using
        ((((p.const_mul k).pow 2).add_const x).sqrt.sqrt)
    have g := (b 0).div (b E) (Real.sqrt_pos.mpr
      (Real.sqrt_pos.mpr (lt_of_le_of_ne he (Ne.symm z)))).ne'
    simpa only [Real.sqrt_zero,zero_div] using g
  · subst q
    simp [pace]
  · rw [if_neg (not_lt.mpr a.le),if_neg a.ne']
    exact Edge.even hk a

theorem ratio_pos (hk : 0 < k) (he : 0 ≤ E) (a : 0 ≤ q) : 0 < ratio k q E := by
  rw [ratio]
  split
  · exact one_pos
  rw [if_neg (not_lt.mpr a)]
  split
  · exact div_pos (Real.sqrt_pos.mpr (pace_pos hk le_rfl one_pos))
      (Real.sqrt_pos.mpr (pace_pos hk he one_pos))
  exact one_pos

theorem active {a : Triple} (nz : a 0 ≠ 0) : a ≠ 0 := fun h => nz (congrFun h 0)

theorem survives (nz : u 0 ≠ 0) : remaining k q e u ≠ 0 :=
  active (by simp [level,remaining,ratio,nz])

theorem positive (hk : 0 < k) (he : 0 < e) (a : 0 ≤ q)
    (nz : ∀ i, u i ≠ 0) : 0 < ‖fringe (remaining k q e u)‖ := by
  have n (i : Fin 3) : 0 < ‖remaining k q e u i‖ := norm_pos_iff.mpr (mul_ne_zero
    (ofReal_ne_zero.mpr (ratio_pos hk (by unfold level;positivity) a).ne') (nz i))
  rw [fringe_norm]
  have m : 0 < mass (remaining k q e u) := mass_pos (survives (nz 0))
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (n 0)) (n 2))
    (pow_pos (n 1) 2)) (pow_pos m 2)

theorem demodulate {x φ : ℝ → ℂ} {θ : ℝ → ℝ} {z : ℂ}
    (h : Tendsto (fun s => φ s * x s - exp (-(I * θ s)) * z) atTop (𝓝 0)) :
    Tendsto (fun s => rotor (θ s) * (φ s * x s)) atTop (𝓝 z) := by
  have w : Tendsto (fun s => rotor (θ s) * (φ s * x s) - z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    refine h.congr fun s => ?_
    have b : rotor (θ s) * exp (-(I * θ s)) = 1 := by
      rw [rotor,← exp_add,add_neg_cancel,exp_zero]
    conv =>
      lhs
      rw [← one_mul ‖_‖,← rotor_unit (θ s),← norm_mul,mul_sub,← mul_assoc _ (exp _),b]
    simp
  simpa using w.add_const z

theorem corrected (hk : 0 < k) (he : 0 < e) (g : growing k q e u f) :
    Tendsto (fun s => turnBy (phases k q e s) (base k q s • f s))
      atTop (𝓝 (remaining k q e u)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have z : 0 ≤ level e i := by unfold level;positivity
  have v := (ratio_limit (q:=q) hk z).ofReal.mul
    (demodulate (φ:=fun s => (Real.sqrt (pace k q (level e i) s) : ℂ))
      (x:=fun s => f s i) (θ:=fun s => phase k q (level e i) s) (g i))
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have n := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pace_pos hk z hs (q:=q))).ne'
  simp only [turnBy,phases,base,Pi.smul_apply,smul_eq_mul,ofReal_div]
  field_simp

end
end SizeRead
