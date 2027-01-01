import HJModes
import HJTilt

/-! # Weak averages of sine modes on the smooth torus -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000

private def cosMode (k : ℕ) : R :=
  ⟨fun x => Real.cos ((k : ℝ) * x 0),
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : I))).cos, by
      intro i x
      by_cases h : i = 0 <;> simp [axis, h, mul_add, Real.cos_add_nat_mul_two_pi]⟩

private theorem cos_eval (k : ℕ) (x : Point) :
    eval x (cosMode k) = Real.cos ((k : ℝ) * x 0) := rfl

private theorem line (k : ℕ) (x : Point) :
    HasDerivAt (fun t : ℝ => (k : ℝ) * (x + t • axis 0) 0) (k : ℝ) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, if_true, mul_one] using
    ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (k : ℝ)

private theorem d_sin (k : ℕ) : chart.d 0 (mode k) = (k : ℝ) • cosMode k := by
  apply eval_ext
  intro x
  have h := (hasDerivAt_axis 0 (mode k) x 0).unique (line k x).sin
  simp only [zero_smul, add_zero] at h
  rw [h, map_smul, cos_eval, smul_eq_mul, mul_comm]

private theorem d_cos (k : ℕ) : chart.d 0 (-cosMode k) = (k : ℝ) • mode k := by
  rw [map_neg]
  apply eval_ext
  intro x
  have h := (hasDerivAt_axis 0 (cosMode k) x 0).unique (line k x).cos
  simp only [zero_smul, add_zero] at h
  rw [map_neg, h, map_smul, mode_eval, smul_eq_mul]
  ring

private theorem avg_bound (a b : R) (hb : ∀ x, |eval x b| ≤ 1) :
    |avg (b*a)| ≤ avg (a*a+1) := by
  have hs (x : Point) := (sq_le_one_iff_abs_le_one _).mpr (hb x)
  have L := avg_pos (a*a+1 + b*a) (fun x => by
    simp only [map_add, map_mul, map_one]
    nlinarith [hs x, sq_nonneg (eval x a + eval x b), sq_nonneg (eval x a)])
  have U := avg_pos (a*a+1 - b*a) (fun x => by
    simp only [map_sub, map_add, map_mul, map_one]
    nlinarith [hs x, sq_nonneg (eval x a - eval x b), sq_nonneg (eval x a)])
  rw [map_add] at L
  rw [map_sub] at U
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weak_of_primitive (f b : ℕ → R)
    (hd : ∀ k, chart.d 0 (b k) = (k:ℝ) • f k)
    (hb : ∀ k x, |eval x (b k)| ≤ 1) (a : R) :
    Tendsto (fun k => avg (a * f k)) atTop (𝓝 0) := by
  let C := avg (chart.d 0 a * chart.d 0 a + 1)
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h := stokes 0 (a * b k)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd, mul_smul_comm, map_add,
    map_smul, smul_eq_mul] at h
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.norm_eq_abs, le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul,
    eq_neg_of_add_eq_zero_left h, abs_neg]
  exact avg_bound _ _ (hb k)

/-- Integrating by parts gives O(1/k) for every fixed smooth smearing. -/
theorem weak_mode (a : R) : Tendsto (fun k => avg (a * mode k)) atTop (𝓝 0) := by
  apply weak_of_primitive mode (fun k => -cosMode k) d_cos _ a
  intro k x
  rw [map_neg, abs_neg, cos_eval]
  exact Real.abs_cos_le_one _

private theorem weak_cos (a : R) : Tendsto (fun k => avg (a * cosMode k)) atTop (𝓝 0) :=
  weak_of_primitive cosMode mode d_sin (fun k x => by rw [mode_eval]; exact Real.abs_sin_le_one _) a

theorem weak_square (a : R) :
    Tendsto (fun k => avg (a * (mode k * mode k))) atTop (𝓝 ((1/2 : ℝ) * avg a)) := by
  have h : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  have c := (weak_cos a).comp h
  have hs (k : ℕ) : a * (mode k * mode k) = (1/2 : ℝ) • (a - a * cosMode (2*k)) := by
    apply eval_ext
    intro x
    rw [map_mul, map_mul, map_smul, map_sub, map_mul, smul_eq_mul, mode_eval, cos_eval,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc, Real.cos_two_mul']
    have e := Real.sin_sq_add_cos_sq ((k:ℝ) * x 0)
    linear_combination (eval x a / 2) * e
  simp only [hs, map_smul, smul_eq_mul, map_sub]
  simpa only [Function.comp_def, sub_zero] using
    ((tendsto_const_nhds (x := avg a)).sub c).const_mul (1/2:ℝ)

def tag (a : R) (k : ℕ) := smearedVolume (a * mode k)

theorem weak_tag (a : R) (z : Q) :
    Tendsto (fun k => region.calculus.value z (tag a k)) atTop (𝓝 0) := by
  simp only [tag, volume_value, mul_right_comm a (mode _)]
  exact weak_mode _

theorem weak_momentum (a : R) (z : Q) (w : Fields J) :
    Tendsto (fun k => pairing (region.mom z (tag a k)) w) atTop (𝓝 0) := by
  simp only [tag, volume_mom, pairing_unpack, unpack_pack, Symbol.test, volume_contract,
    mul_right_comm a (mode _)]
  exact weak_mode _

theorem weak_twice (N a : R) (z : Q) :
    Tendsto (fun k => region.calculus.value z (smearedVolume (N * (a*mode k) * (1*mode k))))
      atTop (𝓝 ((1/2:ℝ) * region.calculus.value z (smearedVolume (N*a)))) := by
  have e (k : ℕ) : N * (a*mode k) * (1*mode k) * (g z).v =
      (N*a * (g z).v) * (mode k * mode k) := by ring
  simp only [volume_value, e]
  exact weak_square _

theorem cast_tendsto {f : ℕ → ℝ} {y : ℝ} (h : Tendsto f atTop (𝓝 y)) :
    Tendsto (fun n => (f n : ℂ)) atTop (𝓝 (y : ℂ)) :=
  (Complex.continuous_ofReal.tendsto y).comp h

#print axioms weak_mode
#print axioms weak_square
#print axioms weak_tag
#print axioms weak_momentum
#print axioms weak_twice
end ADM.Quantum.HJ.Oscillation
