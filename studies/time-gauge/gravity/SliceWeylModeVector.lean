import SliceWeylModeGauge
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # A smooth coordinate displacement gives a pure gauge Hessian

Local coordinates in this file are (η,x). The vector X is contravariant.
A lowered component is obtained by multiplying by the corresponding sign. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open scoped ContDiff

abbrev Function4 := One → ℝ
abbrev Vector4 := Axis → Function4

def basisVector (i : Axis) : One := Pi.single i 1

def grad (i : Axis) (g : Function4) : Function4 := fun z => fderiv ℝ g z (basisVector i)

def hessian (g : Function4) (z : One) : Two := fun i j => grad i (grad j g) z

variable {z : One} {g h : Function4} {X : Vector4}

private theorem grad_smooth {n : ℕ} (hg : ContDiffAt ℝ (n+1 : ℕ) g z) (i : Axis) :
    ContDiffAt ℝ n (grad i g) z := by
  exact (hg.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

private theorem iter_grad (hg : ContDiffAt ℝ 2 g z) (i j : Axis) :
    grad i (grad j g) z = fderiv ℝ (fderiv ℝ g) z (basisVector i) (basisVector j) := by
  have hD := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  unfold grad
  rw [(hD.clm_apply (hasFDerivAt_const (basisVector j) z)).fderiv]
  simp

theorem commute_grad (hg : ContDiffAt ℝ 2 g z) (i j : Axis) :
    grad i (grad j g) z = grad j (grad i g) z := by
  rw [iter_grad hg,iter_grad hg]
  exact hg.isSymmSndFDerivAt (by simp) _ _

theorem hessian_add (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    hessian (g+h) z = hessian g z + hessian h z := by
  funext i j
  have he : grad j (g+h) =ᶠ[𝓝 z] grad j g + grad j h := by
    filter_upwards [hg.eventually (by simp),hh.eventually (by simp)] with y gy hy
    simp only [grad,fderiv_add (gy.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num)),ContinuousLinearMap.add_apply,Pi.add_apply]
  have gg : ContDiffAt ℝ 1 (grad j g) z := grad_smooth (n := 1) hg j
  have gh : ContDiffAt ℝ 1 (grad j h) z := grad_smooth (n := 1) hh j
  change fderiv ℝ (grad j _) z _ = _
  rw [he.fderiv_eq,fderiv_add (gg.differentiableAt le_rfl) (gh.differentiableAt le_rfl)]
  rfl

theorem hessian_const_mul (hg : ContDiffAt ℝ 2 g z) (b : ℝ) :
    hessian (b • g) z = b • hessian g z := by
  funext i j
  have he : grad j (b • g) =ᶠ[𝓝 z] b • grad j g := by
    filter_upwards [hg.eventually (by simp)] with y gy
    change fderiv ℝ (b • g) y _ = _
    rw [fderiv_const_smul (gy.differentiableAt (by norm_num))]
    rfl
  have gg : ContDiffAt ℝ 1 (grad j g) z := grad_smooth (n := 1) hg j
  change fderiv ℝ (grad j _) z _ = _
  rw [he.fderiv_eq,fderiv_const_smul (gg.differentiableAt le_rfl)]
  rfl

def vectorThird (X : Vector4) (z : One) : Four :=
  fun a b i j => sign j * grad a (grad b (grad i (X j))) z

theorem vector_commuting (hX : ∀ i, ContDiffAt ℝ 3 (X i) z) : Commuting (vectorThird X z) := by
  constructor
  · intro i j k l
    have hh : ContDiffAt ℝ 2 (grad k (X l)) z := grad_smooth (n := 2) (hX l) k
    rw [vectorThird,commute_grad hh]
    rfl
  · intro i j k l
    have he : grad j (grad k (X l)) =ᶠ[𝓝 z] grad k (grad j (X l)) := by
      filter_upwards [(hX l).eventually (by simp)] with y hy
      exact commute_grad (hy.of_le (by norm_num)) j k
    change sign l * fderiv ℝ (grad j _) z _ = _
    rw [he.fderiv_eq]
    rfl

/-- The infinitesimal Lie derivative after dividing the metric by its
background scale, with arbitrary extra infinitesimal conformal rescaling. -/
def displacement (X : Vector4) (φ : Function4) (i j : Axis) : Function4 :=
  sign j • grad i (X j) + sign i • grad j (X i) + (2*flat i j) • φ

def componentsDD (G : Axis → Axis → Function4) (z : One) : Four :=
  fun a b i j => hessian (G i j) z a b

theorem displacement_jet (hX : ∀ i, ContDiffAt ℝ 3 (X i) z) (hφ : ContDiffAt ℝ 2 g z) :
    componentsDD (displacement X g) z =
      gauge (vectorThird X z) + pureTrace (hessian g z) := by
  funext a b i j
  have hi : ContDiffAt ℝ 2 (grad i (X j)) z := grad_smooth (n := 2) (hX j) i
  have hj : ContDiffAt ℝ 2 (grad j (X i)) z := grad_smooth (n := 2) (hX i) j
  have hi' : ContDiffAt ℝ 2 (sign j • grad i (X j)) z := hi.const_smul (sign j)
  have hj' : ContDiffAt ℝ 2 (sign i • grad j (X i)) z := hj.const_smul (sign i)
  have hs : ContDiffAt ℝ 2 (sign j • grad i (X j) + sign i • grad j (X i)) z := hi'.add hj'
  have ht : ContDiffAt ℝ 2 ((2*flat i j) • g) z := hφ.const_smul (2*flat i j)
  unfold componentsDD displacement
  rw [hessian_add hs ht,
    hessian_add hi' hj',hessian_const_mul hi,hessian_const_mul hj,hessian_const_mul hφ]
  simp only [gauge,vectorThird,pureTrace,hessian,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem invariant (hX : ∀ i, ContDiffAt ℝ 3 (X i) z) (hφ : ContDiffAt ℝ 2 g z)
    (D : Four) : linear (D + componentsDD (displacement X g) z) = linear D := by
  rw [displacement_jet hX hφ,← add_assoc,linear_gauge _ (vector_commuting hX)]

#print axioms vector_commuting
#print axioms displacement_jet
#print axioms invariant
end ADM.Slice.Tidal.Mode
