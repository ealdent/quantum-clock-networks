import Formal.ClockRepeatDateMinimum

/-!
Sharp four-input bound across clocks and schedules, including the equality case and the six-dimensional value.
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

def best (d : ℕ) := 1/2 + LateSign.peak d / Real.sqrt 2

theorem fixed (u : Orbit f) (q : Witness f t) (p : 0 < t) (k : Fintype.card X ≤ t+1) :
    high f t ≤ best (t+1) ∧ (high f t = best (t+1) ↔ LastSignal.OptimalShape f t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u k q.1
  have h : 0 < Real.sqrt 2 := by positivity
  rw [high,best,add_le_add_iff_left,div_le_div_iff_of_pos_right h,add_right_inj,
    div_left_inj' h.ne']
  exact ⟨LastSignal.maximum c,LastSignal.observable c⟩

theorem universal (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    let w := forecast f r s (d-1)
    (Achieves C x r w ∧ Ceiling C x r w) ∧ w ≤ best d ∧
      (w = best d ↔ repeats r s (d-1) ∧ LastSignal.OptimalShape f (d-1)) := by
  have y := (LastWindow.shell u e C d₀ p).mp q
  have a := fixed (SignWindow.clock u e) y (by omega) (by omega)
  rw [show d-1+1=d by omega] at a
  have k := shell u e C d₀ p q h
  refine ⟨k.1,k.2.1.trans a.1,?_⟩
  dsimp only
  rw [← k.2.2.1,← a.2]
  exact ⟨fun z => ⟨k.2.1.antisymm (a.1.trans z.ge),a.1.antisymm (z.ge.trans k.2.1)⟩,
    fun j => j.1.trans j.2⟩

theorem attain (d : ℕ) (p : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) ∧
      (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ∧
      ∀ s, Achieves C x (calendar s (d-1)) (best d) ∧ Ceiling C x (calendar s (d-1)) (best d) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le p
  rw [show d=n+2 by omega]
  obtain ⟨b,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  have u := LateSign.valid n h (LateSign.turn_unit n)
  obtain ⟨C⟩ := UnitaryClock.realize u
  have e := LateSign.ready n
  have y := (LateSign.attain n).1
  have z := fun m => (ShellSign.integer C e m).trans (y m)
  refine ⟨_,_,_,_,C,LateSign.size n,u,e,y,z,fun s => ?_⟩
  have a := best_schedule u e C (LateSign.size n) (by omega) z s
  have w : high (LateSign.orbit n (LateSign.stay (n+2)) (LateSign.leak (n+2))
      (LateSign.turn n)) (n+1) = best (n+2) := by
    rw [high,FourDates.radius,LateSign.strength n h b]
    rfl
  rw [← w]
  exact a

theorem six : best 6 = 1/2+27*Real.sqrt 2/512 ∧
    0.57457766832 < best 6 ∧ best 6 < 0.57457766833 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have y : best 6 = 1/2+27*Real.sqrt 2/512 := by
    rw [best,LateSign.six,add_right_inj]
    field_simp
    nlinarith
  rw [y]
  have p := Real.sqrt_nonneg 2
  refine ⟨rfl,?_,?_⟩ <;> nlinarith

end ClockNetwork.RepeatDate
