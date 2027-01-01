import TorusOrbitBoundMargins

/-! # Weighted estimates with separate strong-path and bulk inputs -/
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


theorem bandTotal_le {f g h : Band → ℝ} {r E : ℝ} (R : Finset Site)
    (hfg : ∀ b, f b ≤ r * (g b + E * h b)) :
    bandTotal R f ≤ r * (bandTotal R g + E * bandTotal R h) := by
  let l := fun b => r * (g b + E * h b)
  have hv : bandTotal R f ≤ bandTotal R l := add_le_add
    (Finset.sum_le_sum fun b _ => hfg (.inl b))
    (Finset.sum_le_sum fun b _ => hfg (.inr b))
  refine hv.trans_eq ?_
  simp only [bandTotal,l,← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem cost_phi {E : ℝ} (he : 0 ≤ E) (hu : E ≤ D / exp 1) :
    E ≤ phi D E := by
  rcases he.eq_or_lt with rfl|he
  · exact (phi_zero D).symm.le
  have h : exp 1 ≤ D/E := (le_div_iff₀' he).mpr ((le_div_iff₀ (Real.exp_pos 1)).mp hu)
  have hh := Real.log_le_log (Real.exp_pos 1) h
  rw [Real.log_exp] at hh
  exact le_mul_of_one_le_right he.le hh

/-- The same ordinary positive weight W is used for the negative norm of
the test gradient and the positive norm of the Hamiltonian Taylor remainder.
The last estimate depends on the strong solution alone. -/
structure WeightedAt (D C r : ℝ) (W : Band → ℝ) (v w : Slots)
    (u : Atlas s c) (e : ChartState → ℝ) (z d : ChartState) : Prop where
  nonneg : 0 ≤ e (weaken d)
  range : e (weaken d) ≤ D / exp 1
  controlQ : SlotError v (slots d.2.1 - slots z.2.1) (e (weaken d))
  controlP : SlotError w (slots d.2.2 - slots z.2.2) (e (weaken d))
  moving : |partialTime e (weaken d) +
    plainDar (energyJet e (weaken d)) (clockJet u z)| ≤ C * phi D (e (weaken d))
  position : ∀ b, momBand (energyJet e (weaken d) - r • linearTerm u z d) b = 0
  bulk : ∀ R, bandTotal R (bulk W r (energyJet e (weaken d))
      (clockJet u d) (clockJet u z) (linearTerm u z d)) ≤ C * e (weaken d)
  strong : ∀ R, bandTotal R (surplus W v w (clockJet u z)) ≤ C

theorem WeightedAt.graph {W : Band → ℝ} {v n : Slots} {r : ℝ} {z : ChartState}
    (h : WeightedAt D C r W v n u e z d) (ha : 0 < a) (hc : 0 ≤ C)
    (hW : ∀ b, 0 < W b) :
    GraphAt a r ((2+64/a)*(2*C) * phi D (e (weaken d))) u e z d := by
  have hφ := cost_phi h.nonneg h.range
  refine ⟨h.moving.trans (mul_le_mul_of_nonneg_right ?_ (h.nonneg.trans hφ)),h.position,?_⟩
  · linarith only [hc,mul_nonneg (show 0 ≤ 64/a by positivity) hc]
  intro R
  refine (bandTotal_le R (graphCost_bound ha hW h.controlQ h.controlP h.nonneg r
    (energyJet e (weaken d)) (clockJet u d) (clockJet u z) (linearTerm u z d))).trans ?_
  rw [mul_assoc (2+64/a)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (add_le_add (h.bulk R) (mul_le_mul_of_nonneg_left (h.strong R) h.nonneg)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hφ hc]

#print axioms WeightedAt.graph
end ADM.Quantum.Osgood
