import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A norm-continuous self-adjoint path on a complex Hilbert space

The propagator is constructed in operator norm. Vector solutions are
unique against arbitrary strongly differentiable competitors.
-/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000


structure Path (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  H : ℝ → E →L[ℂ] E
  continuous : Continuous H
  hermitian : ∀ t, IsSelfAdjoint (H t)

namespace Path

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local instance realE : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

variable [CompleteSpace E]

def generator (A : Path E) (κ t : ℝ) : E →L[ℂ] E :=
  (-Complex.I * (κ : ℂ)) • A.H t

theorem generator_apply (A : Path E) (κ t : ℝ) (x : E) :
    A.generator κ t x = (-Complex.I * (κ : ℂ)) • A.H t x := rfl

theorem generator_equation (A : Path E) (κ t : ℝ) (x : E) :
    Complex.I • A.generator κ t x = (κ : ℂ) • A.H t x := by
  rw [generator_apply,smul_smul,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

theorem generator_skew (A : Path E) (κ t : ℝ) (x y : E) :
    ⟪x,A.generator κ t y⟫_ℂ + ⟪A.generator κ t x,y⟫_ℂ = 0 := by
  have h : ⟪A.H t x,y⟫_ℂ = ⟪x,A.H t y⟫_ℂ := (A.hermitian t).isSymmetric x y
  rw [generator_apply,generator_apply,inner_smul_right,inner_smul_left,
    h,map_mul,Complex.conj_neg_I,Complex.conj_ofReal]
  ring

theorem generator_continuous (A : Path E) (κ : ℝ) :
    Continuous (A.generator κ) := A.continuous.const_smul _

/-- Left multiplication, acting on operators. -/
def action (A : Path E) (κ t : ℝ) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  ContinuousLinearMap.compL ℂ E E E (A.generator κ t)

theorem action_continuous (A : Path E) (κ : ℝ) : Continuous (A.action κ) :=
  (ContinuousLinearMap.compL ℂ E E E).continuous.comp (A.generator_continuous κ)

def Solves (A : Path E) (κ : ℝ) (J : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ J, HasDerivAt x (A.generator κ t (x t)) t

def Flow (A : Path E) (κ : ℝ) (J : Set ℝ) (U : ℝ → E →L[ℂ] E) : Prop :=
  ∀ t ∈ J, HasDerivAt U (A.action κ t (U t)) t

variable {A : Path E} {κ s t : ℝ} {J K : Set ℝ} {x y : ℝ → E}
    {U V : ℝ → E →L[ℂ] E}

theorem Solves.sub (h : A.Solves κ J x) (g : A.Solves κ J y) : A.Solves κ J (x-y) := by
  intro t ht
  rw [Pi.sub_apply,map_sub]
  exact (h t ht).sub (g t ht)

theorem Solves.inner_eq (h : A.Solves κ J x) (g : A.Solves κ J y)
    (ho : IsOpen J) (hc : Convex ℝ J) (hs : s ∈ J) (ht : t ∈ J) :
    ⟪x t,y t⟫_ℂ = ⟪x s,y s⟫_ℂ := by
  have hd (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun v => ⟪x v,y v⟫_ℂ) 0 u := by
    have e := (h u hu).inner ℂ (g u hu)
    rwa [generator_skew] at e
  exact ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

theorem Solves.norm_eq (h : A.Solves κ J x)
    (ho : IsOpen J) (hc : Convex ℝ J) (hs : s ∈ J) (ht : t ∈ J) :
    ‖x t‖ = ‖x s‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) (x t),norm_eq_sqrt_re_inner (𝕜:=ℂ) (x s),
    h.inner_eq h ho hc hs ht]

theorem Solves.unique (h : A.Solves κ J x) (g : A.Solves κ J y)
    (ho : IsOpen J) (hc : Convex ℝ J) (hs : s ∈ J) (he : x s = y s) : EqOn x y J := by
  intro t ht
  have e := (h.sub g).norm_eq ho hc hs ht
  simpa only [Pi.sub_apply,he,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] using e

theorem Flow.apply (h : A.Flow κ J U) (z : E) : A.Solves κ J (fun t => U t z) := by
  intro t ht
  let L := (ContinuousLinearMap.apply ℂ E z).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt t (h t ht)

theorem Flow.unique (h : A.Flow κ J U) (g : A.Flow κ J V)
    (ho : IsOpen J) (hc : Convex ℝ J) (hs : s ∈ J) (he : U s = V s) : EqOn U V J := by
  intro t ht
  apply ContinuousLinearMap.ext
  intro z
  exact (h.apply z).unique (g.apply z) ho hc hs (congrArg (fun L : E →L[ℂ] E => L z) he) ht

theorem Flow.mono (h : A.Flow κ J U) (hk : K ⊆ J) : A.Flow κ K U :=
  fun t ht => h t (hk ht)

theorem Flow.congr (h : A.Flow κ J U) (ho : IsOpen J) (he : EqOn V U J) :
    A.Flow κ J V := by
  intro t ht
  rw [he ht]
  exact (h t ht).congr_of_eventuallyEq ((ho.eventually_mem ht).mono fun _ hu => he hu)

#print axioms Solves.unique
#print axioms Flow.unique
#print axioms Flow.apply

end Path
end ADM.Quantum.TorusUnitary
