import TorusOrbitBoundBlockCap

/-! # Activation and cancellation without an auxiliary penalty -/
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


theorem ClipBound.activation (h : ClipBound a J) (ha : 0 < a)
    (hx : ‖x₀‖ ≤ a/4) (hp : ‖p₀‖ ≤ a/4) (L M : Differential)
    (s t : ℝ) (x p : Slots) (b : Band) :
    |bandDar a x p L M b - bandDar a 0 0 L M b| ≤
      J^2 * (128/a * (magBand L b * magBand M b *
        jointGap (world s t ha x p) (s+t,x₀,p₀) b)) := by
  by_cases he : jointGap (world s t ha x p) (s+t,x₀,p₀) b < a/16
  · rw [bandDar_near ha hx hp he,sub_self,abs_zero]
    have hm := magBand_nonneg M b
    have hl := magBand_nonneg L b
    have hg := jointGap_nonneg (world s t ha x p) (s+t,x₀,p₀) b
    positivity
  refine (abs_sub _ _).trans ((add_le_add (h.dar_all L M x p b)
    (h.dar_all L M 0 0 b)).trans ?_)
  have hg := mul_le_mul_of_nonneg_left (le_of_not_gt he)
    (show 0 ≤ J^2*(128/a)*(magBand L b*magBand M b) from
      mul_nonneg (by positivity) (mul_nonneg (magBand_nonneg _ _) (magBand_nonneg _ _)))
  refine le_trans (le_of_eq ?_) (hg.trans_eq ?_)
  · field_simp
    ring
  ring

/-- The skew part disappears even when both Jacobians are active and distinct. -/
theorem split_band (L M M₀ A : Differential) (r a : ℝ) (x p : Slots) (b : Band) :
    bandDar a x p L M b - bandDar a 0 0 L M₀ b =
      bandDar a x p (L - r • A) A b +
      bandDar a x p L (M - M₀ - A) b +
      (bandDar a x p L M₀ b - bandDar a 0 0 L M₀ b) := by
  simp only [bandDar,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [dar,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- Nonnegative ordinary coefficient products. The final weight reads the
position and momentum errors relative to the prescribed site envelopes.
There is no clipping map or derivative in this quantity. -/
def graphCost (a r : ℝ) (d z : ChartState) (L M M₀ A : Differential) (b : Band) :=
  (posBand (L - r • A) b ^ 2 + momBand A b ^ 2) +
  4 * (magBand L b * magBand (M - M₀ - A) b) +
  128/a * (magBand L b * magBand M₀ b * jointGap d z b)

theorem ClipBound.defect (h : ClipBound a J) (ha : 0 < a)
    (hx : ‖x₀‖ ≤ a/4) (hp : ‖p₀‖ ≤ a/4) {M₀ : Differential} {r : ℝ}
    (s t : ℝ) (x p : Slots) (b : Band) (hm : momBand (L - r • A₀) b = 0) :
    |bandDar a x p L M b - bandDar a 0 0 L M₀ b| ≤
      J^2 * graphCost a r (world s t ha x p) (s+t,x₀,p₀) L M M₀ A₀ b := by
  rw [split_band L M M₀ A₀ r]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h.dar_position _ A₀ x p b hm) (h.dar_all L (M - M₀ - A₀) x p b)))
    (h.activation ha hx hp L M₀ s t x p b)).trans_eq ?_)
  unfold graphCost
  ring

#print axioms ClipBound.activation
#print axioms split_band
#print axioms ClipBound.defect
end ADM.Quantum.Osgood
