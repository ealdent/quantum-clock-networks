import TorusOsgoodInterior

/-! # Canonical form of the continuum transport term with its precise sign -/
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

variable (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
  (t : ℝ) (z : AllMode → ℂ)

theorem clock_interior_grad (i : Mode R) :
    ((clock_interior frame ρ w R t z).symbol.grad i).val (z ∘ embed R) =
      lowGradient frame ρ w i (z ∘ embed R) (fullPoint frame ρ w t z) := by
  have hk (x : Mode R → ℂ) : DifferentiableAt ℝ (fullPoint frame ρ w t ∘ put (embed R) z) x := by
    obtain ⟨A,hA⟩ := sample_cap frame ρ w.pos R
    obtain ⟨y,hy⟩ := fullPoint_slice frame ρ w R t z
    rw [hy]
    exact ((hA.comp (JetCap.dilate _ frame.positive.le)).shift y).diff (mem_univ _)
  have hj := (einstein_smooth w (fullPoint_mem frame ρ w t
    (put (embed R) z (z ∘ embed R)))).differentiableAt (by norm_num)
  change selector i (fderiv ℝ (einstein u ∘ (fullPoint frame ρ w t ∘ put (embed R) z))
    (z ∘ embed R)) = _
  rw [fderiv_comp _ (f:=fullPoint frame ρ w t ∘ put (embed R) z) hj (hk _),Function.comp_apply,put_self]
  obtain ⟨y,hy⟩ := fullPoint_slice frame ρ w R t z
  rw [hy,fderiv_const_add]
  rfl

theorem fullBracket_poisson {G : Probe (Mode R)} (hg : BddTwo G) :
    fullBracket frame ρ w t hg z =
      (poisson frame.hbar (clock_interior frame ρ w R t z).symbol hg.symbol).value (z ∘ embed R) := by
  simp only [fullBracket,contraction,poisson,ordered,clock_interior_grad]

theorem interior_quadrature (h : ℝ) (F : Detector) (i : Mode R) (r : ℂ) :
    quadrature h (F.toProbe.interior (embed R) z) i r (z ∘ embed R) =
      quadrature h F.toProbe (embed R i) r z := by
  change (along (axis i r) (F.env.val ∘ put (embed R) z) (z ∘ embed R)).re / _ = _
  rw [along_put,Function.comp_apply,put_self]
  rfl

theorem fullBracket_formula {G : Probe (Mode R)} (hg : BddTwo G) :
    fullBracket frame ρ w t hg z =
      ∑ i : Mode R,
        (quadrature frame.hbar G i 1 (z ∘ embed R) *
          quadrature frame.hbar (clockK frame ρ w t).toProbe (embed R i) Complex.I z -
         quadrature frame.hbar G i Complex.I (z ∘ embed R) *
          quadrature frame.hbar (clockK frame ρ w t).toProbe (embed R i) 1 z) := by
  rw [fullBracket_poisson,canonical_bracket frame.hbar_pos]
  apply Finset.sum_congr rfl
  intro i _
  have h1 := interior_quadrature z frame.hbar (clockK frame ρ w t) i 1
  have h2 := interior_quadrature z frame.hbar (clockK frame ρ w t) i Complex.I
  rw [← h1,← h2]
  rfl

#print axioms fullBracket_formula
end ADM.Quantum.Osgood
