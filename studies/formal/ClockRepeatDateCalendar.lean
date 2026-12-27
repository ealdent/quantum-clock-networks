import Formal.ClockRepeatDateCopies

/-!
With four ports supplied independently at freely chosen dates, there is a unique maximizing multiset up to the choice of which central date to repeat.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

def high (f : ℕ → X → ℂ) (t : ℕ) := 1/2 + radius f t / Real.sqrt 2

def repeats (r : Fin 4 → ℕ) (s t : ℕ) := ¬ Function.Injective r ∧ Covers r s t

def forecast (f : ℕ → X → ℂ) (r : Fin 4 → ℕ) (s t : ℕ) :=
  if Function.Injective r then FourDates.prediction f r s t else
  if Covers r s t then high f t else 1/2

theorem normalize (x : ℝ) : Real.sqrt 2*x/2 = x / Real.sqrt 2 := by
  apply (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
  linear_combination x/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem neutral (q : Witness f t) : 1/2 < center f t :=
  lt_add_of_pos_right _ (div_pos (abs_pos.mpr q.2) (by positivity))

theorem better (q : Witness f t) : center f t < high f t :=
  add_lt_add_left (div_lt_div_of_pos_left (abs_pos.mpr q.2)
    (by positivity : 0 < Real.sqrt 2) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2:ℝ)<3))) _

theorem repeated (u : Orbit f) (v : Orbit g) (k : Mirror f g) (q : Witness f t)
    (p : 0 < t) (h : ∀ i, r i ∈ Set.Icc s (s+2*t)) (y : ¬ Function.Injective r) :
    FourDates.Value (f ∘ r) (g ∘ r) (if Covers r s t then high f t else 1/2) := by
  obtain ⟨σ,a⟩ := choose y
  have w := raw u v k a
  rw [LastSignal.placement u q.1 p (h _) (h _) (h _),covers a,normalize] at w
  split
  next b => rw [if_pos b] at w; exact w
  next b => rw [if_neg b,zero_div,add_zero] at w; exact w

theorem schedules (u : Orbit f) (v : Orbit g) (k : Mirror f g)
    (p : 0 < t) (d₀ : Fintype.card X ≤ t+1) (q : Delayed f g t)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*t)) :
    let w := forecast f r s t
    FourDates.Value (f ∘ r) (g ∘ r) w ∧ w ≤ high f t ∧
      (w = high f t ↔ repeats r s t) ∧ (center f t < w ↔ repeats r s t) := by
  have a := (LastWindow.classification u v k d₀ p).mp q
  dsimp only [forecast,repeats]
  by_cases b : Function.Injective r
  · have l := FourDates.all u v k p d₀ q (r:=r) (s:=s) ⟨b,h⟩
    have e := l.2.1.trans_lt (better a)
    rw [if_pos b]
    exact ⟨l.1,e.le,iff_of_false e.ne (fun y => y.1 b),
      iff_of_false (not_lt.mpr l.2.1) (fun y => y.1 b)⟩
  rw [if_neg b,and_iff_right b]
  refine ⟨repeated u v k a p h b,?_⟩
  split
  next c => exact ⟨le_rfl,iff_of_true rfl c,iff_of_true (better a) c⟩
  next c =>
    have x := (neutral a).trans (better a)
    exact ⟨x.le,iff_of_false x.ne c,iff_of_false (neutral a).not_gt c⟩

end ClockNetwork.RepeatDate
