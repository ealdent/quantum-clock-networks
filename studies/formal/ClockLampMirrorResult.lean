import Formal.ClockLampMirrorDecode

/-!
Complete classification of exact tasks with positive
worst-case noise tolerance for the calibrated family.
No additional offset or second column can enlarge it.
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
variable {Y : Type} {b c : Bool}

variable {P : Task Y}

theorem Factors.decode (m : Factors α a P) (C : Calibrated α β a) (d : Resolved a h) :
    Fourteen a h P := by
  obtain ⟨r,j⟩ := m
  obtain ⟨D,δ,e,w⟩ := decide_direction C.toSetting d
  refine ⟨r ∘ D,δ/2,half_pos e,?_⟩
  intro μ ν p t f b x k
  obtain ⟨u,l⟩ := project (t:=t) (f:=f) (b:=b) (x:=x) C p e k
  exact (congrArg r (w u _ x l)).trans (j μ ν p t f b).symm

theorem invariant_bit (C : Calibrated α β a) (d : Resolved a h) :
    Fourteen a h (fun μ _ _ f b => parity α μ f b) :=
  Factors.decode ⟨id,fun _ _ _ _ _ _ => rfl⟩ C d

theorem complete (C : Calibrated α β a) (d : Resolved a h) (P : Task Y) :
    (Whole a P ↔ Factors α a P) ∧
    (Fourteen a h P ↔ Factors α a P) ∧
    ((∃ ε, 0 < ε ∧ Apart a ε P) ↔ Factors α a P) := by
  have q : (∃ ε, 0 < ε ∧ Apart a ε P) → Factors α a P := by
    rintro ⟨_,e,p⟩
    exact factor p e C
  have r (x : Factors α a P) := x.decode C d
  exact ⟨⟨fun w => q w.apart,fun x => (r x).whole⟩,
    ⟨fun j => q j.whole.apart,r⟩,⟨q,fun x => (r x).whole.apart⟩⟩

theorem no_orientation (C : Calibrated α β a) :
    ¬ Whole a (fun _ _ _ f _ => f) := by
  intro w
  obtain ⟨_,e,q⟩ := w.apart
  exact Bool.noConfusion (q.swap (t:=0) (f:=true) (b:=true) e C)

end ClockNetwork.LampMirror
