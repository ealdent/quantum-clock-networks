import GowdyBeamOrbit

/-! # A simultaneous limit for every positive Planck parameter tending to zero -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (K K_pos K_gt K_limit)
open Set

abbrev small : Filter ℝ := 𝓝[>] (0:ℝ)
def R (h : ℝ) := 1/Real.sqrt h
def idx (h : ℝ) := ⌊Real.sqrt (Real.sqrt (Real.sqrt (R h)))⌋₊
def wave (h : ℝ) := K (idx h)
def gain (A : ℝ) := Real.sqrt Real.pi * A
def extent (A h : ℝ) := gain A * R h
def mass (A h : ℝ) := weight (idx h) (extent A h)
def ψ (A h : ℝ) (t : Time) := flying (idx h) (extent A h) t

theorem unit (A h : ℝ) (t : Time) : ‖ψ A h t‖ = 1 := flying_unit _ _ _

theorem R_pos {h : ℝ} (hh : 0 < h) : 0 < R h := by unfold R; positivity
theorem wave_pos (h : ℝ) : 0 < wave h := K_pos _
theorem wave_gt (h : ℝ) : 1 < wave h := K_gt _
theorem h_pos : ∀ᶠ h in small, 0 < h := self_mem_nhdsWithin
theorem gain_pos {A : ℝ} (ha : 0 < A) : 0 < gain A := by unfold gain; positivity
theorem gain_sq (A : ℝ) : gain A^2 = circumference * Defect.J A := by
  rw [gain,mul_pow,Real.sq_sqrt Real.pi_pos.le,circumference,Defect.J]
  ring

theorem sqrt_top : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b^2)).mono fun _ => Real.le_sqrt_of_sq_le

theorem R_limit : Tendsto R small atTop := by
  unfold R
  simpa only [small,Function.comp_def,Real.sqrt_inv,one_div] using
    sqrt_top.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))

theorem idx_limit : Tendsto idx small atTop :=
  tendsto_nat_floor_atTop.comp (sqrt_top.comp (sqrt_top.comp (sqrt_top.comp R_limit)))

theorem wave_limit : Tendsto wave small atTop := K_limit.comp idx_limit

theorem inv_wave : Tendsto (fun h => 1 / wave h) small (𝓝 0) :=
  tendsto_const_nhds.div_atTop wave_limit

theorem wave_rate : Tendsto (fun h => wave h^5 / R h) small (𝓝 0) := by
  have he : Tendsto (fun h => (3:ℝ)^8 * (1/wave h)^3) small (𝓝 0) := by
    simpa using (inv_wave.pow 3).const_mul ((3:ℝ)^8)
  refine squeeze_zero' ?_ ?_ he
  · exact h_pos.mono fun h hh => div_nonneg (pow_nonneg (wave_pos h).le 5) (R_pos hh).le
  filter_upwards [h_pos,idx_limit.eventually (eventually_ge_atTop 1)] with h hh hn
  let u := Real.sqrt (Real.sqrt (Real.sqrt (R h)))
  have hu : 0 ≤ u := by unfold u; positivity
  have hn' : (1:ℝ) ≤ (idx h:ℝ) := by exact_mod_cast hn
  have hw : wave h ≤ 3*u := by
    have hf : (idx h:ℝ) ≤ u := Nat.floor_le hu
    simp only [wave,K,Nat.cast_add,Nat.cast_ofNat]
    linarith
  have hs : u^8 = R h := by
    rw [show u^8 = ((u^2)^2)^2 by ring]
    unfold u
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (R_pos hh).le]
  have hb := pow_le_pow_left₀ (wave_pos h).le hw 8
  rw [mul_pow,hs] at hb
  have hk := wave_pos h
  have hr := R_pos hh
  field_simp
  linarith

variable {A : ℝ}

theorem guaranteed (ha : 0 < A) :
    ∀ᶠ h in small, reserve ≤ mass A h^2 * (extent A h * wave h) := by
  have hp := gain_pos ha
  have he : Tendsto (extent A) small atTop := R_limit.const_mul_atTop hp
  have hf : Tendsto (fun h => 12*circumference*(wave h^5/R h)) small (𝓝 0) := by
    simpa using wave_rate.const_mul (12*circumference)
  filter_upwards [h_pos,he.eventually (eventually_ge_atTop 1),
    hf.eventually (ge_mem_nhds (show 0 < Real.exp (-2)*gain A by positivity))] with h hh hr hm
  apply weight_lower (idx h) hr
  change 12*circumference*wave h^5 ≤ Real.exp (-2)*(gain A*R h)
  rw [←mul_div_assoc] at hm
  exact ((div_le_iff₀ (R_pos hh)).mp hm).trans_eq (mul_assoc _ _ _)

theorem mass_pos (ha : 0 < A) : ∀ᶠ h in small, 0 < mass A h := by
  filter_upwards [guaranteed ha] with h hh
  have h0 : 0 ≤ mass A h := norm_nonneg _
  refine lt_of_le_of_ne h0 ?_
  intro he
  rw [←he,zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  exact reserve_pos.not_ge hh

theorem precision (ha : 0 < A) :
    Tendsto (fun h => wave h^2 / (R h * mass A h)) small (𝓝 0) := by
  have hx : Tendsto (fun h => Real.sqrt ((gain A/reserve) * (wave h^5/R h))) small (𝓝 0) := by
    simpa using (wave_rate.const_mul (gain A/reserve)).sqrt
  refine squeeze_zero' ?_ ?_ hx
  · filter_upwards [h_pos,mass_pos ha] with h hh hm
    have hr := R_pos hh
    positivity
  filter_upwards [h_pos,mass_pos ha,guaranteed ha] with h hh hm hg
  have hr := R_pos hh
  have hk := wave_pos h
  have hp := gain_pos ha
  have hb := reserve_pos
  unfold extent at hg
  apply Real.le_sqrt_of_sq_le
  field_simp
  linarith

#print axioms wave_rate
#print axioms guaranteed
#print axioms precision

end ADM.Gowdy.Beam
