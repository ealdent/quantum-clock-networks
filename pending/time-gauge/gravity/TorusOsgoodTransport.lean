import TorusOsgoodGradient
import TorusOsgoodInstrument

/-! # Poisson bracket of the continuum clock energy with a cylindrical test -/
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

variable {B : Detector} {G : Probe (Mode R)}
  (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

/-- First-order differential expression. The variable p is the weakened chart
argument. The raw retained coordinates x are held fixed when passing to the limit. -/
def contraction (hg : BddTwo G) (x : Mode R → ℂ) (p : ChartState) : ℝ :=
  (2/frame.hbar) * (∑ i, conj (lowGradient frame ρ w i x p) * (hg.symbol.grad i).val x).im

theorem contraction_cont (hg : BddTwo G) (x : Mode R → ℂ) :
    ContinuousOn (contraction frame ρ w hg x) (compactSet s a) := by
  unfold contraction
  refine continuousOn_const.mul (Complex.continuous_im.comp_continuousOn ?_)
  exact continuousOn_finset_sum _ (fun i _ =>
    (continuous_star.comp_continuousOn (gradient_cont frame ρ w i x)).mul continuousOn_const)

theorem contraction_cap (hg : BddTwo G) :
    ∃ C : ℝ, ∀ (x : Mode R → ℂ) (p : ChartState), p ∈ compactSet s a →
      |contraction frame ρ w hg x p| ≤ C := by
  obtain ⟨M,hM⟩ := gradient_cap frame ρ w R
  refine ⟨|2/frame.hbar| * ∑ i : Mode R, (‖selector i‖ * M) * (hg.symbol.grad i).cap,?_⟩
  intro x p hp
  rw [contraction,abs_mul]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))) (abs_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hM i x p hp) ((hg.symbol.grad i).bounded x)
    (norm_nonneg _) ((norm_nonneg _).trans (hM i x p hp))

def fullPoint (t : ℝ) (z : AllMode → ℂ) : ChartState :=
  weaken (data frame ρ w.pos frame.unit (time s a (s+t)) z)

def fullBracket (t : ℝ) (hg : BddTwo G) (z : AllMode → ℂ) : ℝ :=
  contraction frame ρ w hg (z ∘ embed R) (fullPoint frame ρ w t z)

theorem bracketPart_contraction (t : ℝ) (h : R ⊆ S) (hg : BddTwo G)
    (hl : B.Lifts (embed R) G) (z : AllMode → ℂ) :
    (bracketPart frame ρ w t h hg hl).value z =
      contraction frame ρ w hg (z ∘ embed R)
        (weaken (cutoff S (data frame ρ w.pos frame.unit (time s a (s+t)) z))) := by
  have he : (z ∘ embed S) ∘ modeIn h = z ∘ embed R :=
    funext fun i => congrArg z (AntiWick.Infinite.embed_grow h i)
  rw [bracketPart_value]
  simp only [contraction,gradient_eq,he,point_at]

theorem fullPoint_mem (t : ℝ) (z : AllMode → ℂ) :
    fullPoint frame ρ w t z ∈ compactSet s a :=
  TorusAtlas.Clip.mem_compactSet (TorusAtlas.Clip.data_mem _ _ _ (time_mem w.pos s (s+t)) _ _)

#print axioms bracketPart_contraction
#print axioms contraction_cap
end ADM.Quantum.Osgood
