import Formal.ClockLampTrialsThreshold

/-!
A pointwise advantage with feedback and unbounded
stopping is equivalent to arbitrarily high uniform
accuracy on one fixed nonadaptive grid.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

open Real

def Reliable (a h : ℝ) (P : LampMirror.Task Y) :=
  ∃ D : Decoder Y, ∀ r : ℝ, 0 < r → ∃ n : ℕ, 0 < n ∧ ∀ μ ν, Calibrated μ ν a →
    ∀ t f b, 1-r ≤ (experiment h D n).hit (column μ ν a t f b) (P μ ν t f b)

theorem many (e : 0 < ε) {r : ℝ} (l : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ loss n ε ≤ r := by
  obtain ⟨n,w⟩ := exists_nat_gt (log (28/r)/ε^2)
  refine ⟨n+1,by omega,(criterion l).mpr ?_⟩
  rw [← log_le_iff_le_exp (by positivity)]
  exact (div_le_iff₀ (sq_pos_of_pos e)).mp (le_trans w.le
    (by exact_mod_cast Nat.le_succ n))

theorem reliable (l : Fourteen a h P) : Reliable a h P := by
  obtain ⟨D,δ,e,g⟩ := l
  refine ⟨D,fun r k => ?_⟩
  obtain ⟨n,j,q⟩ := many e k
  exact ⟨n,j,fun _ _ C t f b =>
    (sub_le_sub_left q 1).trans (confidence (a:=a) (h:=h) (D:=D) (P:=P) g e j C t f b)⟩

theorem Reliable.better (l : Reliable a h P) : Better a P := by
  obtain ⟨D,g⟩ := l
  obtain ⟨n,_,w⟩ := g (1/4) (by norm_num)
  exact ⟨fixed (experiment h D n),fun _ _ C t f b =>
    ⟨0,lt_of_lt_of_le (by norm_num) (w _ _ C t f b)⟩⟩

theorem complete (C : Calibrated α β a) (d : Resolved a h) (P : LampMirror.Task Y) :
    (Better a P ↔ Factors α a P) ∧ (Reliable a h P ↔ Factors α a P) := by
  have m (q : Factors α a P) : Reliable a h P := reliable (q.decode C d)
  exact ⟨⟨fun l => l.factors C,fun q => (m q).better⟩,
    ⟨fun l => l.better.factors C,m⟩⟩

end ClockNetwork.LampTrials
