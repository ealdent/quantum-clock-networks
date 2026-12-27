import Formal.ClockPhaseCodeEntropyBound

/-!
The infimum is log 28 nats even for ordered schedules with a
designated last reading, a prescribed gap and at most 773 labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}

open Filter Topology

theorem allowance (d : 0 < ε) :
    ∃ p y : ℝ, 0 < p ∧ p < 1/28 ∧ 0 < y ∧
      773*y + (1-28*p) * (-Real.log y) < ε := by
  let y := ε/1546
  let f (p : ℝ) := 773*y + (1-28*p)*(-Real.log y)
  have m : f (1/28) < ε := by unfold f y; linarith
  have c : Continuous f := by unfold f; fun_prop
  have g : ∀ᶠ p in 𝓝[<] (1/28:ℝ), f p < ε :=
    c.continuousWithinAt (s:=Set.Iio _) (gt_mem_nhds m)
  have v : ∀ᶠ p in 𝓝[<] (1/28:ℝ), 0 < p :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  have u : ∀ᶠ p in 𝓝[<] (1/28:ℝ), p < 1/28 := self_mem_nhdsWithin
  obtain ⟨p,l,q,r⟩ := (v.and (u.and g)).exists
  exact ⟨p,y,l,q,by unfold y; positivity,r⟩

def entropies (a z t : ℝ) : Set ℝ :=
  {H | ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (k : A),
    Fintype.card A ≤ 773 ∧ Function.Injective R.time ∧ R.time k = t ∧
    (∀ j, j ≠ k → R.time j < z) ∧ H = entropy R}

theorem shannon (h : a ≠ 0) (o : z ≤ t) :
    IsGLB (entropies a z t) (Real.log 28) := by
  constructor
  · rintro _ ⟨A,f,R,k,_,_,_,_,rfl⟩
    exact lower R
  intro H g
  by_contra! u
  obtain ⟨p,y,v,d,l,m⟩ := allowance (sub_pos.mpr u)
  obtain ⟨A,f,R,j,n,q,w,r,e,b,_⟩ := heavy h v d o
  have x : H ≤ entropy R := g ⟨A,f,R,j 0,n,q,r,b,rfl⟩
  linarith only [x,overhead R n w e l,m]

end ClockNetwork.PhaseCode
