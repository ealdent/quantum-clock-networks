import TorusOrbitBoundQuadratic

/-! # Momentum variation of the Hessian error -/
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


theorem diagonal_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X →L[ℝ] ℝ) (hA : ∀ v w, A v w = A w v) (r : ℝ) (y v : X) :
    HasDerivAt (fun t : ℝ => (r/2)*A (y+t • v) (y+t • v)) (r*A y v) 0 := by
  have h : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hv := ((A.hasFDerivAt.comp_hasDerivAt _ h).clm_apply h).const_mul (r/2)
  simp only [zero_smul,add_zero,Function.comp_apply,hA v y] at hv
  rwa [show r/2*(A y v + A y v) = r*A y v by ring] at hv

theorem Center.test_direction (h : Center s a Z) (w : Window u a)
    (hU : ContDiff ℝ 2 U₀) (r : ℝ) (hd : d ∈ domain s a)
    (v : ChartState) (hv : v.1 = 0) :
    energyJet (quadratic u r Z U₀) (weaken d) v =
      r * linearTerm u (Z d.1) d v +
        fderiv ℝ U₀ (weaken (d - Z d.1)).2.1 (weaken v).2.1 := by
  have hz := w.inside _ (h.inside _ (domain_iff.mp hd).1)
  have h₁ := ((h.test_smooth w hU r (mem_compactSet hd)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (chart_direction (weaken d) (weaken v))
    (by simp)
  rw [linearTerm_eq_weak hz,ContinuousLinearMap.comp_apply]
  have h₂ := diagonal_deriv (weakMatrix u (weaken (Z d.1))) (weakMatrix_symm hz.relaxed) r
    (weaken (d - Z d.1)) (weaken v)
  have h₃ : HasDerivAt (fun t : ℝ => (weaken (d - Z d.1)).2.1 + t • (weaken v).2.1)
      (weaken v).2.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (weaken v).2.1).const_add
      (weaken (d - Z d.1)).2.1
  have h₄ := ((hU.contDiffAt (x:=(weaken (d - Z d.1)).2.1)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h₃ (by simp)
  refine h₁.unique ((h₂.add h₄).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  have hb : basePoint Z (weaken d + t • weaken v) = weaken (Z d.1) := by
    change weaken (Z (d.1 + t*v.1)) = _
    rw [hv,mul_zero,add_zero]
  have he : displacement Z (weaken d + t • weaken v) = weaken (d - Z d.1) + t • weaken v := by
    rw [displacement,hb,map_sub,add_sub_right_comm]
  rw [Function.comp_apply,quadratic,he,hb]
  rfl

theorem Center.test_position (h : Center s a Z) (w : Window u a)
    (hU : ContDiff ℝ 2 U₀) (r : ℝ) (hd : d ∈ domain s a) (b : Band) :
    momBand (energyJet (quadratic u r Z U₀) (weaken d) -
      r • linearTerm u (Z d.1) d) b = 0 := by
  have hh (k : Fin 2) :
      (energyJet (quadratic u r Z U₀) (weaken d) - r • linearTerm u (Z d.1) d)
        (0,0,basisBand b k) = 0 := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      h.test_direction w hU r hd _ rfl]
    have he : (weaken (0,0,basisBand b k)).2.1 = 0 :=
      (TorusAtlas.weakCoord.map_zero)
    rw [he,map_zero,add_zero,sub_self]
  rw [momBand,hh,hh,abs_zero,add_zero]

#print axioms Center.test_direction
#print axioms Center.test_position
end ADM.Quantum.Osgood
