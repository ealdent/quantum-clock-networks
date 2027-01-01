import TorusOsgoodTurn
import TorusOsgoodGenerator

/-! # Charge invariance and the exact low-sector formula at each finite cutoff -/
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


theorem enlarged_lifts {B : Detector} {G : Probe (Mode R)}
    (h : R ⊆ S) (hl : B.Lifts (embed R) G) :
    B.Lifts (embed S) (G.extend (modeIn h)) := by
  intro z
  rw [hl]
  exact congrArg G.value (funext fun i => congrArg z (AntiWick.Infinite.embed_grow h i).symm)

def liftedPoisson {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ AllMode) (h : ℝ)
    {F G : Probe ι} (hf : BddTwo F) (hg : BddTwo G) {A B : Detector}
    (ha : A.Lifts e F) (hb : B.Lifts e G) : Detector where
  toProbe := (poisson h hf.symbol hg.symbol).extend e
  invariant i t z := poisson_invariant hf hg (ha.invariant i) (hb.invariant i) h t (z ∘ e)

variable {B : Detector} {G : Probe (Mode R)}

def bracketPart (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (h : R ⊆ S) (hg : BddTwo G) (hl : B.Lifts (embed R) G) : Detector :=
  liftedPoisson (embed S) frame.hbar (gen_smooth frame ρ w S t) (hg.extend (modeIn h))
    (gen_lifts frame ρ w S t) (enlarged_lifts h hl)

theorem bracketPart_value (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (h : R ⊆ S) (hg : BddTwo G) (hl : B.Lifts (embed R) G) (z : AllMode → ℂ) :
    (bracketPart frame ρ w t h hg hl).value z =
      (2/frame.hbar) * (∑ i : Mode R,
        conj (((generator frame ρ w S t).grad (modeIn h i)).val (z ∘ embed S)) *
          (hg.symbol.grad i).val (z ∘ embed R)).im := by
  change (2/frame.hbar) * (ordered (generator frame ρ w S t)
    (enlarged (modeIn h) hg) (z ∘ embed S)).im = _
  rw [enlarged_ordered]
  have he : (z ∘ embed S) ∘ modeIn h = z ∘ embed R :=
    funext fun i => congrArg z (AntiWick.Infinite.embed_grow h i)
  rw [he]

theorem bracketPart_section (t : ℝ) (h : R ⊆ S) (hg : BddTwo G) (hl : B.Lifts (embed R) G)
    {j k : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (ha : ∀ z, secondCost (Finset.univ.map (modeIn h)) (generator frame ρ w S t) z ≤
      frame.hbar^2*j^2)
    (hb : ∀ z, secondCost Finset.univ hg.symbol z ≤ frame.hbar^2*k^2) :
    Section frame.hbar (j*k) (clockPart frame ρ w S t) B (bracketPart frame ρ w t h hg hl) := by
  refine ⟨S,generator frame ρ w S t,enlarged (modeIn h) hg,Finset.univ.map (modeIn h),
    j,k,hj,hk,le_rfl,enlarged_cyl _ _,ha,?_,gen_lifts _ _ _ _ _,enlarged_lifts h hl,fun _ => rfl⟩
  intro z
  rw [enlarged_cost]
  exact hb _

#print axioms bracketPart_value
#print axioms bracketPart_section
end ADM.Quantum.Osgood
