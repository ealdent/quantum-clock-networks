import TorusOsgoodGenerator

/-! # Differentiation with arbitrary fixed exterior labels -/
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


def variation (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ)
    (R : Finset Site) (x : Mode R → ℂ) :=
  fderiv ℝ (fun y => sample frame ρ a R (frame.unit • y)) x

def lowGradient (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (_w : Window u a)
    (i : Mode R) (x : Mode R → ℂ) (p : ChartState) : ℂ :=
  selector i ((fderiv ℝ (einstein u) p).comp (variation frame ρ a R x))

theorem gradient_eq (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : R ⊆ S) (t : ℝ) (z : Mode S → ℂ) (i : Mode R) :
    ((generator frame ρ w S t).grad (modeIn h i)).val z =
      lowGradient frame ρ w i (z ∘ modeIn h) (point frame ρ w S t z) := by
  have he := congrFun (grad_put (modeIn h) z (generator frame ρ w S t) i) (z ∘ modeIn h)
  rw [Function.comp_apply,put_self] at he
  obtain ⟨M,hM⟩ := gen_low_cap frame ρ w R
  have hq := hM frame rfl S h t z
  have hd : Differentiable ℝ ((genProbe frame ρ w S t).env.val ∘ put (modeIn h) z) :=
    fun x => hq.diff (mem_univ x)
  refine he.symm.trans ?_
  change annihilate i ((genProbe frame ρ w S t).env.val ∘ put (modeIn h) z) _ = _
  rw [selector_eq hd,Function.comp_apply,gen_form,Function.comp_assoc]
  obtain ⟨L,hL⟩ := low_point_cap frame ρ w R
  have hh := (hL frame rfl S h t z).diff (mem_univ (z ∘ modeIn h))
  have hj := (einstein_smooth w (point_mem frame ρ w S t
    (put (modeIn h) z (z ∘ modeIn h)))).differentiableAt (by norm_num)
  rw [fderiv_comp _ (f:=point frame ρ w S t ∘ put (modeIn h) z) hj hh]
  rw [Function.comp_apply,put_self]
  obtain ⟨y,hy⟩ := point_slice (β:=frame) rfl ρ w h t z
  rw [hy,fderiv_const_add]
  rfl

theorem gradient_cont (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Mode R) (x : Mode R → ℂ) :
    ContinuousOn (lowGradient frame ρ w i x) (compactSet s a) := by
  intro y hy
  have he := ((einstein_smooth w hy).fderiv_right (m:=1) (by norm_num)).continuousAt
  have hc := ((ContinuousLinearMap.compL ℝ (Mode R → ℂ) ChartState ℂ).flip
    (variation frame ρ a R x)).continuous
  exact ((selector i).continuous.comp hc).continuousAt.comp he |>.continuousWithinAt

theorem gradient_cap (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (R : Finset Site) :
    ∃ C : ℝ, ∀ (i : Mode R) (x : Mode R → ℂ) (p : ChartState), p ∈ compactSet s a →
      ‖lowGradient frame ρ w i x p‖ ≤ ‖selector i‖ * C := by
  obtain ⟨A,hA⟩ := sample_cap frame ρ w.pos R
  obtain ⟨B,hB⟩ := einstein_cap w
  have hk := hA.comp (JetCap.dilate _ frame.positive.le)
  refine ⟨(B*1)*((A*1+A*1*1)*frame.unit),fun i x y hy => ?_⟩
  exact ((selector i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hB.first y hy) (hk.first x (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hB.first y hy))))
    (norm_nonneg _))

#print axioms gradient_eq
#print axioms gradient_cont
#print axioms gradient_cap
end ADM.Quantum.Osgood
