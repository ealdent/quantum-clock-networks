import TorusOrbitBoundDefect

/-! # Removing the auxiliary finite section in the classical graph estimate -/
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


def bandTotal (R : Finset Site) (f : Band → ℝ) :=
  (∑ g, f (.inl g)) + ∑ i ∈ R, f (.inr i)

theorem bandTotal_abs {f g c₀ : Band → ℝ} {r : ℝ} (R : Finset Site)
    (h : ∀ b, |f b - g b| ≤ r * c₀ b) :
    |bandTotal R f - bandTotal R g| ≤ r * bandTotal R c₀ := by
  unfold bandTotal
  rw [add_sub_add_comm,mul_add,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  exact (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h (.inl b)))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h (.inr b))))

theorem bandTotal_dar (R : Finset Site) (x p : Slots) (a : ℝ) (L M : Differential) :
    bandTotal R (bandDar a x p L M) = finiteDar a x p L M R := by
  have hs (g : Fin 5) : bandDar a x p L M (.inl g) = shearDar a x p L M g := by
    rw [bandDar,Fin.sum_univ_two]
    simp [clippedBand,shearDar,dar]
  rw [bandTotal,finiteDar]
  simp only [hs]
  rfl

theorem finiteDar_limit (hs : Summable (waveDar a x p L M)) :
    Tendsto (finiteDar a x p L M) atTop (𝓝 (fullDar a x p L M)) :=
  hs.hasSum.const_add _

theorem ClipBound.infinite (h : ClipBound a J) (ha : 0 < a)
    (hx : ‖x₀‖ ≤ a/4) (hp : ‖p₀‖ ≤ a/4) {M₀ : Differential} {r : ℝ}
    (s t : ℝ) (x p : Slots) (hm : ∀ b, momBand (L - r • A₀) b = 0)
    (hs : Summable (waveDar a x p L M)) (hz : Summable (waveDar a 0 0 L M₀))
    (he : ∀ R, bandTotal R
      (graphCost a r (world s t ha x p) (s+t,x₀,p₀) L M M₀ A₀) ≤ B) :
    |fullDar a x p L M - fullDar a 0 0 L M₀| ≤ J^2 * B := by
  refine le_of_tendsto' ((finiteDar_limit hs).sub (finiteDar_limit hz)).abs ?_
  intro R
  rw [← bandTotal_dar,← bandTotal_dar]
  exact (bandTotal_abs R (fun b => h.defect ha hx hp s t x p b (hm b))).trans
    (mul_le_mul_of_nonneg_left (he R) (sq_nonneg J))

#print axioms ClipBound.infinite
end ADM.Quantum.Osgood
