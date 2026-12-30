import TorusOrbitBoundBlocks

/-! # Uniform estimates for the block Jacobians -/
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
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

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

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}


theorem ClipBound.nonnegative (h : ClipBound a J) : 0 ≤ J :=
  (norm_nonneg _).trans (h.2 0)

theorem ClipBound.coefficients (h : ClipBound a J) (x : Slots) (b : Band) (k : Fin 2) :
    ∃ r s : ℝ, |r| ≤ J ∧ |s| ≤ J ∧
      clippedBand a x b k = r • basisBand b 0 + s • basisBand b 1 := by
  cases b with
  | inl g =>
    by_cases hk : k = 0
    · refine ⟨deriv (single a) (x.1 g),0,?_,?_,?_⟩
      · simpa only [Real.norm_eq_abs] using h.2 (x.1 g)
      · simpa only [abs_zero] using h.nonnegative
      · simp [hk,basisBand,clippedBand,clipSingle]
    exact ⟨0,0,by simpa using h.nonnegative,by simpa using h.nonnegative,
      by simp [clippedBand,hk]⟩
  | inr i =>
    let v := fderiv ℝ (circularClip a) (x.2 i) (planeAxis k)
    have he (l : Fin 2) : |v l| ≤ J :=
      (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm v l).trans (h.plane _ _))
    exact ⟨v 0,v 1,he 0,he 1,rfl⟩

theorem ClipBound.test (h : ClipBound a J) (L : Differential) (x : Slots)
    (b : Band) (k : Fin 2) :
    |L (0,clippedBand a x b k,0)| ≤ J * posBand L b ∧
    |L (0,0,clippedBand a x b k)| ≤ J * momBand L b := by
  obtain ⟨r,s,hr,hs,he⟩ := h.coefficients x b k
  have hh (v w : ℝ) : |r*v + s*w| ≤ J * (|v| + |w|) := by
    rw [mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have hq : ((0,clippedBand a x b k,0) : ChartState) =
      r • ((0,basisBand b 0,0) : ChartState) + s • ((0,basisBand b 1,0) : ChartState) := by
    simp [he]
  have hp : ((0,0,clippedBand a x b k) : ChartState) =
      r • ((0,0,basisBand b 0) : ChartState) + s • ((0,0,basisBand b 1) : ChartState) := by
    simp [he]
  rw [hq,hp]
  simp only [map_add,map_smul,smul_eq_mul]
  exact ⟨hh _ _,hh _ _⟩

theorem ClipBound.both (h : ClipBound a J) (L : Differential) (x : Slots)
    (b : Band) (k : Fin 2) :
    |L (0,clippedBand a x b k,0)| ≤ J * magBand L b ∧
    |L (0,0,clippedBand a x b k)| ≤ J * magBand L b :=
  ⟨(h.test L x b k).1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (momBand_nonneg _ _)) h.nonnegative),
   (h.test L x b k).2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (posBand_nonneg _ _)) h.nonnegative)⟩

theorem ClipBound.dar_all (h : ClipBound a J) (L M : Differential) (x p : Slots) (b : Band) :
    |bandDar a x p L M b| ≤ 4 * J^2 * (magBand L b * magBand M b) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => dar_estimate (h.both L x b k).1
    (h.both L p b k).2 (h.both M x b k).1 (h.both M p b k).2).trans_eq ?_
  rw [Fin.sum_univ_two]
  ring

theorem ClipBound.dar_position (h : ClipBound a J) (L M : Differential)
    (x p : Slots) (b : Band) (hm : momBand L b = 0) :
    |bandDar a x p L M b| ≤ J^2 * (posBand L b ^ 2 + momBand M b ^ 2) := by
  have hb (k : Fin 2) :
      |dar L M (clippedBand a x b k) (clippedBand a p b k)| ≤
      (J * posBand L b) * (J * momBand M b) := by
    have hz := (h.test L p b k).2
    rw [hm,mul_zero,abs_nonpos_iff] at hz
    rw [dar,hz,zero_mul,sub_zero,abs_mul]
    have hh := (h.test L x b k).1
    exact mul_le_mul hh (h.test M p b k).2 (abs_nonneg _) ((abs_nonneg _).trans hh)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hb k).trans ?_)
  rw [Fin.sum_univ_two]
  linarith only [mul_nonneg (sq_nonneg J) (sq_nonneg (posBand L b - momBand M b))]

#print axioms ClipBound.dar_all
#print axioms ClipBound.dar_position
end ADM.Quantum.Osgood
