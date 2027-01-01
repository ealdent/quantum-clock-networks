import TorusOrbitBoundMassTest

/-! # Smooth physical Hessian-plus-position energy with frequency-uniform tests -/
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

variable {e : ChartState → ℝ} {d : ChartState}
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

open TorusAtlas.Clip (compact_subset domain_iff)
variable {r : ℝ} {z y : ChartState} {Z : ℝ → ChartState}


variable {U₀ : Coord → ℝ}

open TorusAtlas (Gauge gauge_exists read)
open TorusSpace (eval)
open TorusAtlas.Smooth (fold_cell fundamental readout_bound)
open TorusAtlas.Project (readout)
open LatticeAtlas (loss loss_pos)
open TensorForm (K_pos K_ge_one)

open LatticeAtlas (reserve budget coefficient)
open TensorForm (Index)
open TorusAtlas (weakCoord)


def referenceCost (u : Atlas s c) (r : ℝ) (Z : ℝ → ChartState) :=
  quadratic u r Z physicalMass

theorem Center.reference_value (h : Center s a Z) (w : Window u a)
    (r : ℝ) (hd : d ∈ domain s a) :
    referenceCost u r Z (weaken d) =
      (r/2) * linearTerm u (Z d.1) d (d - Z d.1) +
        ((∑ g, (d - Z d.1).2.1.1 g ^ 2) +
          ∑' i, coefficient (d - Z d.1).2.1.2 i ^ 2) := by
  rw [referenceCost,h.test_value w _ _ hd]
  exact congrArg (_ + ·) (physicalMass_apply (d - Z d.1).2.1)

theorem box_length (hd : d ∈ domain s a) (hz : z ∈ domain s a) :
    ‖d-z‖ ≤ 2*a := by
  rw [← dist_eq_norm,two_mul]
  exact (dist_triangle d (s,0,0) z).trans
    (add_le_add (Metric.mem_closedBall.mp hd) ((dist_comm (s,0,0) z).le.trans (Metric.mem_closedBall.mp hz)))

theorem coeff_box (hd : d ∈ domain s a) (hz : z ∈ domain s a) (i : Index) :
    |coefficient (d-z).2.1.2 i| ≤ 2*a := by
  rw [coefficient,abs_mul,abs_of_pos (envelope_pos i)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (envelope_small _)).trans ?_
  rw [← Real.norm_eq_abs]
  exact (((d-z).2.1.2.norm_coe_le_norm i).trans ((norm_snd_le _).trans
    ((norm_fst_le _).trans (norm_snd_le _)))).trans (box_length hd hz)

theorem Center.reference_cap (h : Center s a Z) (w : Window u a) (r : ℝ) :
    ∃ B ≥ 0, ∀ d ∈ domain s a, ∀ i : Site,
      TestsWave (energyJet (referenceCost u r Z) (weaken d)) i B := by
  obtain ⟨M,hM,hm⟩ := linearTerm_control w
  have ha := w.pos
  refine ⟨|r| * (M*(2*a)) + 2*(2*a),by positivity,fun d hd i k => ?_⟩
  have hz := h.inside _ (domain_iff.mp hd).1
  have hs := box_length (compact_subset s a (mem_compactSet hd))
    (compact_subset s a (mem_compactSet hz))
  have hb := mul_le_mul_of_nonneg_left hs hM
  have h₁ := (hm _ hz _ hd i k).1.trans hb
  have h₂ := (hm _ hz _ hd i k).2.trans hb
  constructor <;> rw [referenceCost,h.test_direction w physicalMass_smooth r hd _ rfl]
  · have hv : (weaken (0,wave i k,0)).2.1 = weakCoord (wave i k) := rfl
    have hy : (weaken (d-Z d.1)).2.1 = weakCoord (d-Z d.1).2.1 := rfl
    rw [hv,hy,mass_wave]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (coeff_box hd hz _) zero_le_two)
  rw [show (weaken (0,0,wave i k)).2.1 = 0 from weakCoord.map_zero,
    map_zero,add_zero,abs_mul]
  exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))

theorem regular_from_box (he : ∀ y ∈ compactSet s a, ContDiffAt ℝ 2 e y)
    (h : ∃ B ≥ 0, ∀ d ∈ domain s a, ∀ i,
      TestsWave (energyJet e (weaken d)) i B) :
    RegularError s a e := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨he,0,B,hB,fun y hy i k => ?_⟩
  have hh (v : ChartState) (hv : ∀ d ∈ domain s a, |energyJet e (weaken d) v| ≤ B) :
      |energyJet e y v| ≤ B := by
    have hc : ContinuousAt (fun z => |energyJet e z v|) y :=
      (((he y hy).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply
        (continuousAt_const (y:=weaken v))).abs
    refine ContinuousWithinAt.closure_le hy hc.continuousWithinAt
      continuousWithinAt_const ?_
    rintro _ ⟨d,hd,rfl⟩
    exact hv d hd
  rw [pow_zero,mul_one]
  exact ⟨hh _ (fun d hd => (h d hd i k).1),hh _ (fun d hd => (h d hd i k).2)⟩

/-- No gradient hypothesis is needed for this physical error. The proof
uses the actual smooth gauge and the torus TT readouts. -/
theorem Center.regular (h : Center s a Z) (w : Window u a) (r : ℝ) :
    RegularError s a (referenceCost u r Z) :=
  regular_from_box (fun _ hy => h.test_smooth w physicalMass_smooth r hy)
    (h.reference_cap w r)

#print axioms Center.reference_value
#print axioms Center.regular
end ADM.Quantum.Osgood
