import Formal.ClockLampMirrorLabels

/-!
Allow an unknown but fixed assignment of preparation
labels and either solution of the phase equation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open LampDirection
variable {μ ν : ℂ} {u ε : ℝ} {f g : Bool}

def observed (α β : ℂ) (a h t : ℝ) (f b : Bool) (i : ℕ) :=
  if b then record α β a h t f i else -record α β a h t f i

theorem labels (C : Calibrated α β a) (D : Calibrated μ ν a) (d : Resolved a h)
    {b c : Bool} (e : ∀ i < 14, observed α β a h t f b i = observed μ ν a h u g c i) :
    b = c ∧ ∀ i < 14, record α β a h t f i = record μ ν a h u g i := by
  cases b <;> cases c <;> simp only [observed,Bool.false_eq_true,if_false,if_true,
    neg_inj] at e
  · exact ⟨rfl,e⟩
  · exact (no_swap D C d (t:=u) (u:=t) (f:=g) (g:=f) (fun i r => (e i r).symm)).elim
  · exact (no_swap C D d (t:=t) (u:=u) (f:=f) (g:=g) e).elim
  exact ⟨rfl,e⟩

theorem classification (C : Calibrated α β a) (D : Calibrated μ ν a) (d : Resolved a h)
    {b c : Bool} :
    (∀ i < 14, observed α β a h t f b i = observed μ ν a h u g c i) ↔
    b = c ∧ ((μ = α ∧ ν = β ∧ u = t ∧ g = f) ∨
             (μ = conj α ∧ ν = conj β ∧ u = -t ∧ g = !f)) := by
  constructor
  · intro e
    obtain ⟨l,j⟩ := labels C D d e
    refine ⟨l,?_⟩
    rcases options C.toSetting D.toSetting with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have r := identify D d j
      exact Or.inl ⟨rfl,rfl,r.2.symm,r.1.symm⟩
    have r := identify D (f:=g) (g:=!f) (t:=u) (u:=-t) d (fun i v => by
      rw [LampMirror.reverse]; exact (j i v).symm)
    exact Or.inr ⟨rfl,rfl,r.2,r.1⟩
  rintro ⟨rfl,⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩⟩ i _
  · rfl
  simp only [observed,LampMirror.reverse]

end ClockNetwork.LampMirror
