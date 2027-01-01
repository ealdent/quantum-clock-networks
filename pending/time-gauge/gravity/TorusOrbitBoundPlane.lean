import TorusOrbitBoundTrial

/-! # True Jacobians of normalized square and radial clips -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

abbrev circularClip (a : ℝ) := TorusAtlas.Clip.pair a

theorem circular_clip_smooth (a : ℝ) : ContDiff ℝ 2 (circularClip a) := by
  have h : ContDiff ℝ 2 (fun x : Plane => sqLength x / a^2) := by
    unfold sqLength
    fun_prop
  exact ((factor_smooth.of_le (WithTop.coe_le_coe.mpr
    (le_top : (2 : ℕ∞) ≤ ⊤))).comp h).smul contDiff_id

theorem single_clip_smooth (a : ℝ) : ContDiff ℝ 2 (single a) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => x^2 / a^2) := (contDiff_id.pow 2).div_const _
  exact ((factor_smooth.of_le (WithTop.coe_le_coe.mpr
    (le_top : (2 : ℕ∞) ≤ ⊤))).comp h).mul contDiff_id

theorem clip_derivative_cap (ha : 0 < a) : ∃ L > 0,
    (∀ x, ‖fderiv ℝ (circularClip a) x‖ ≤ L) ∧ (∀ x, ‖deriv (single a) x‖ ≤ L) := by
  have hw : ProfileReduction (circularClip a) := by
    refine ProfileReduction.radial (Q:=fun x : Plane => sqLength x / a^2)
      (by unfold sqLength; fun_prop) ?_ a ha.le ?_
    · intro k x
      simp only [sqLength,Pi.smul_apply,smul_eq_mul]
      ring
    · intro x hx
      have he := (div_le_iff₀ (pow_pos ha 2)).mp hx
      refine (pi_norm_le_iff_of_nonneg ha.le).mpr fun j => ?_
      have hj : (x j)^2 ≤ sqLength x := by fin_cases j <;> simp [sqLength] <;> positivity
      rw [Real.norm_eq_abs]
      apply le_of_sq_le_sq _ ha.le
      rw [sq_abs]
      linarith only [he,hj]
  have hh : ProfileReduction (single a) := by
    refine ProfileReduction.radial (Q:=fun x : ℝ => x^2 / a^2) (by fun_prop) ?_ a ha.le ?_
    · intro k y
      simp [mul_pow,mul_div_assoc]
    · intro y hy
      rw [Real.norm_eq_abs]
      refine le_of_sq_le_sq ?_ ha.le
      rw [sq_abs]
      simpa only [one_mul] using (div_le_iff₀ (pow_pos ha 2)).mp hy
  obtain ⟨L,hL⟩ := hw.bounded (circular_clip_smooth a)
  obtain ⟨N,hN⟩ := hh.bounded (single_clip_smooth a)
  refine ⟨max (max L N) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (fun x => ((hL x).1.trans (le_max_left L N)).trans (le_max_left _ _)),fun x => ?_⟩
  rw [norm_deriv_eq_norm_fderiv]
  exact ((hN x).1.trans (le_max_right L N)).trans (le_max_left _ _)

def lineLift (i : Site) : Plane →L[ℝ] Coord :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x 0 • wave i 0 + x 1 • wave i 1
    map_add' := by intro x y; simp only [Pi.add_apply,add_smul]; abel
    map_smul' := by intro r x; simp [smul_add,smul_smul] }

theorem lineLift_slots (i j : Site) (v : Plane) :
    (slots (lineLift i v)).2 j =
      if j = i then (envelope (idx i 0))⁻¹ • v else 0 := by
  change (slots (v 0 • wave i 0 + v 1 • wave i 1)).2 j = _
  by_cases h : j = i
  · subst j
    have hb : idx i 0 ≠ idx i 1 := by simp [idx]
    have he : envelope (idx i 1) = envelope (idx i 0) := rfl
    funext k
    fin_cases k <;> simp [slots,wave,tone_apply,hb,hb.symm,he,mul_comm]
  have he (k l : Fin 2) : idx j k ≠ idx i l := fun e => h (congrArg site e)
  funext k
  simp [slots,wave,tone_apply,h,he]

#print axioms clip_derivative_cap
#print axioms lineLift_slots
end ADM.Quantum.Osgood
