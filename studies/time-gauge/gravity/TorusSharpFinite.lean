import TorusSharpFiniteClip

/-! # A finite physical reading at any center inside the decoded interval -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set Polynomial
open scoped Topology InnerProductSpace
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}

variable {d : ℝ} {x y : ↥neutral}

/-- One estimate controls both the deviation about a target and the norm
distance from the sharp graph value. No unit norm is required. -/
theorem Reading.finite_norm (R : Reading ha k i A L b) (hk : 0 < k) (hb : b ≠ 0)
    (hm : Maximal L) (hd : k/2*b = d) (hx : Scaled L d x y) (n : ℕ) {c : ℝ}
    (hc : |c| ≤ k/2*(n:ℝ)) :
    max ‖sensor ha hk A n x - (c:ℂ) • x‖ ‖sensor ha hk A n x - y‖ ≤
      ‖y - (c:ℂ) • x‖ + (k/2/((n:ℝ)+1)) * ‖x‖ := by
  have ht := ((R.recovers hk hb hm hd).limit x y).mp hx
  have he : Tendsto (fun m : ℕ => k/2/((n:ℝ)+1) + 2*(k/2/((m:ℝ)+1)))
      atTop (𝓝 (k/2/((n:ℝ)+1))) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero,add_zero] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (k/2)).const_mul 2).const_add
        (k/2/((n:ℝ)+1)))
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.max (ht.const_sub (sensor ha hk A n x)).norm)
    ((ht.sub_const ((c:ℂ) • x)).norm.add (he.mul_const ‖x‖)) ?_
  filter_upwards [eventually_ge_atTop n] with m hmn
  exact R.finite_compare hk hmn hc x

theorem Reading.finite_precise (R : Reading ha k i A L b) (hk : 0 < k) (hb : b ≠ 0)
    (hm : Maximal L) (hd : k/2*b = d) (hx : Scaled L d x y) (n : ℕ) {c : ℝ}
    (hc : |c| ≤ k/2*(n:ℝ)) :
    ‖sensor ha hk A n x - (c:ℂ) • x‖^2 ≤
      2*(‖y - (c:ℂ) • x‖^2 + (k/2/((n:ℝ)+1))^2 * ‖x‖^2) := by
  have h₁ := (max_le_iff.mp (R.finite_norm hk hb hm hd hx n hc)).1
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  nlinarith only [sq_nonneg (‖y - (c:ℂ) • x‖ - k/2/((n:ℝ)+1) * ‖x‖)]

theorem Reading.finite_centered (R : Reading ha k i A L b) (hk : 0 < k) (hb : b ≠ 0)
    (hm : Maximal L) (hd : k/2*b = d) (hx : Scaled L d x y) (n : ℕ) {c : ℝ}
    (hc : |c| ≤ k/2*(n:ℝ)) :
    ‖sensor ha hk A n x - (c:ℂ) • x‖^2 ≤
      2*(‖y - (c:ℂ) • x‖^2 + (k/2)^2 * ‖x‖^2) := by
  refine (R.finite_precise hk hb hm hd hx n hc).trans ?_
  have hl : k/2/((n:ℝ)+1) ≤ k/2 :=
    div_le_self (half_pos hk).le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  gcongr

theorem finite_Q (ha : 0 < a) (ρ : TorusQuantum.Width) (hh : 0 < h) (i : Fin 5)
    (hx : Scaled (Q i) (positionScale ρ h) x y) (n : ℕ) {c : ℝ}
    (hc : |c| ≤ positionScale ρ h/2*(n:ℝ)) :
    ‖sensorQ ha ρ hh i n x - (c:ℂ) • x‖^2 ≤
      2*(‖y - (c:ℂ) • x‖^2 + (positionScale ρ h/2)^2 * ‖x‖^2) :=
  (readingQ ha ρ h i).finite_centered (scale_pos ρ hh) (by norm_num)
    (Q_maximal i) (by ring) hx n hc

theorem finite_P (ha : 0 < a) (ρ : TorusQuantum.Width) (hh : 0 < h) (i : Fin 5)
    (hx : Scaled (P h i) (positionScale ρ h)⁻¹ x y) (n : ℕ) {c : ℝ}
    (hc : |c| ≤ momentumScale ρ h/2*(n:ℝ)) :
    ‖sensorP ha ρ hh i n x - (c:ℂ) • x‖^2 ≤
      2*(‖y - (c:ℂ) • x‖^2 + (momentumScale ρ h/2)^2 * ‖x‖^2) := by
  refine (readingP ha ρ h i hh).finite_centered (momentum_pos ρ hh) (inv_ne_zero hh.ne')
    (P_maximal h i) ?_ hx n hc
  have hn := (scale_pos ρ hh).ne'
  have hp := scale_pair ρ hh
  field_simp
  nlinarith only [hp]

#print axioms Reading.finite_norm
#print axioms Reading.finite_precise
#print axioms Reading.finite_centered
#print axioms finite_Q
#print axioms finite_P
end ADM.Quantum.Sharp.Free
