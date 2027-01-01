import TorusOsgoodUnits

/-! # Planck's constant cancels exactly in the classical transport term -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}

variable {G : Probe (Mode R)}

theorem variation_units (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (R : Finset Site) (x : Mode R → ℂ) :
    variation frame ρ a R x =
      frame.unit • variation (unitFrame β) ρ a R (frame.unit • x) := by
  have he : unitFrame frame = unitFrame (unitFrame β) := by
    cases frame
    cases β
    simp only [unitFrame] at *
    cases hb
    rfl
  have hs : sample frame ρ a R = sample (unitFrame β) ρ a R := by
    funext z
    rw [sample,sample,he]
  obtain ⟨_,hq⟩ := sample_cap (unitFrame β) ρ ha R
  unfold variation
  rw [hs,fderiv_units (fun y => hq.diff (mem_univ y))]
  simp only [unitFrame,one_smul]

theorem gradient_units (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (w : Window u a) (i : Mode R) (x : Mode R → ℂ) (p : ChartState) :
    lowGradient frame ρ w i x p =
      (frame.unit:ℂ) * lowGradient (unitFrame β) ρ w i (frame.unit • x) p := by
  rw [lowGradient,lowGradient,variation_units hb ρ w.pos]
  rw [ContinuousLinearMap.comp_smul,map_smul,Complex.real_smul]

theorem fullPoint_units (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (z : AllMode → ℂ) :
    fullPoint frame ρ w t z = fullPoint (unitFrame β) ρ w t (frame.unit • z) := by
  rw [fullPoint,fullPoint,unit_data hb]
  rfl

theorem contraction_units (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (w : Window u a) (hg : BddTwo G) (x : Mode R → ℂ) (p : ChartState) :
    contraction frame ρ w (hg.dilate frame.positive.le) x p =
      contraction (unitFrame β) ρ w hg (frame.unit • x) p := by
  have he (i : Mode R) :
      conj (lowGradient frame ρ w i x p) * ((hg.dilate frame.positive.le).symbol.grad i).val x =
        (frame.hbar:ℂ) * (conj (lowGradient (unitFrame β) ρ w i (frame.unit • x) p) *
          (hg.symbol.grad i).val (frame.unit • x)) := by
    rw [gradient_units hb,grad_units hg frame.positive.le,map_mul,Complex.conj_ofReal,ScaleTT.Frame.hbar,Complex.ofReal_pow]
    ring
  unfold contraction
  simp_rw [he]
  rw [← Finset.mul_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    show (unitFrame β).hbar = 1 by simp [ScaleTT.Frame.hbar,unitFrame],
    ← mul_assoc,div_mul_cancel₀ _ frame.hbar_pos.ne',div_one]

theorem bracket_units (hb : frame.width = β.width) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (hg : BddTwo G) (z : AllMode → ℂ) :
    fullBracket frame ρ w t (hg.dilate frame.positive.le) z =
      fullBracket (unitFrame β) ρ w t hg (frame.unit • z) := by
  rw [fullBracket,fullBracket,fullPoint_units hb,contraction_units hb]
  rfl

#print axioms contraction_units
#print axioms bracket_units
end ADM.Quantum.Osgood
