import Formal.ClockLampTrialsLocal

/-!
Even a pointwise majority at some finite horizon for
each possible input forces the answer to factor through
the same parity. There need be no uniform success gap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}
variable {t u : ℝ} {f b : Bool} (w : Better a P) (C : Calibrated α β a)
include w C

theorem Better.mirror :
    P (conj α) (conj β) (-t) (!f) b = P α β t f b := by
  obtain ⟨_,e,m⟩ := w.local_answer C t f b
  apply m _ _ (calibrate C)
  intro j s
  have k := both (α:=α) (β:=β) (t:=t) (a:=a) (f:=f) s
  unfold column delay
  split <;> [rw [k.1];rw [k.2]] <;> simpa using e.le

theorem Better.reduce :
    P α β t f b = P α β 0 (if b then f else !f) true := by
  cases b
  · exact (w.swap C).trans (w.no_date C)
  exact w.no_date C

theorem Better.factors : Factors α a P := by
  refine ⟨fun j => P α β 0 j true,?_⟩
  intro μ ν p t f b
  rcases options C.toSetting p.toSetting with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [parity,if_pos rfl]
    exact w.reduce C
  have r := w.mirror (t:=-t) (f:=!f) (b:=b) C
  rw [neg_neg,Bool.not_not] at r
  rw [r,parity,if_neg (distinct_phase C.toSetting).symm]
  simpa only [Bool.not_not] using (w.reduce (t:=-t) (f:=!f) (b:=b) C)

omit w in
theorem hidden_label (D : Process Bool) :
    ∃ t f b, ∀ n, (D.step n).hit (column α β a t f b) f ≤ 1/2 := by
  by_contra! j
  have l : Better a (fun μ _ _ f _ => if μ = α then f else !f) := by
    refine ⟨D,fun μ ν p t f b => ?_⟩
    dsimp only
    rcases options C.toSetting p.toSetting with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [if_pos rfl]
      exact j t f b
    rw [if_neg (distinct_phase C.toSetting).symm]
    have z : column (conj α) (conj β) a t f b = column α β a (-t) (!f) b := by
      funext i s
      have m := both (α:=α) (β:=β) (a:=a) (t:=-t) (f:=!f) s
      rw [neg_neg,Bool.not_not] at m
      unfold column delay
      split <;> [exact m.1;exact m.2]
    rw [z]
    exact j _ _ _
  have m := l.swap (f:=true) (t:=0) (b:=true) C
  simp at m

end ClockNetwork.LampTrials
