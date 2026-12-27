import Formal.ClockReturnTwistStart

/-!
The real predecessor cannot distinguish the sign. The marked-coordinate phase gives the sharp integer span, with an explicit signed triangle at the original labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

theorem ready (n : ℕ) : dot (ket (high n)) (ket (high n)) = 1 := by
  rw [LateSign.basis,if_pos rfl]

theorem erase (n : ℕ) : phased n balanced 1 = realStep n balanced := by
  have h : mark n 1 = fun _ => 1 := by funext i; simp [mark]
  have k : ∀ {Y : Type} [Fintype Y] (M : Mat Y), M * diagonal (fun _ : Y => (1:ℂ)) = M := by
    intro Y _ M
    ext i j
    rw [cols,mul_one]
  rw [phased,h,k]

theorem predecessor (n : ℕ) :
    Equivalent (step n balanced balanced (-1)) (start n) (original n) (ket (high n)) := by
  have r : Equivalent (twisted n balanced balanced 1) (start n) (phased n balanced 1)
      (ket (high n)) := ⟨_,_,identification n balanced 1⟩
  rw [untwisted,erase] at r
  exact r.trans (comparison n).flip

theorem blind (n : ℕ) :
    RayFrame.Same (SignWindow.run (original n) (ket (high n)))
      (SignWindow.run (original n)ᴴ (ket (high n))) := by
  have h := original_unit n
  have u := ready n
  have g : Gap (LateSign.orbit n balanced balanced (-1)) (n+1) :=
    fun i p q => LateSign.quiet _ _ _ p (by omega)
  have v := LateSign.valid n balance.2 (by simp : Complex.normSq (-1) = 1)
  have e := (LastWindow.dichotomy (SignWindow.clock v (LateSign.ready n))
    (opposite v (LateSign.ready n)) (SignWindow.mirror v (LateSign.ready n))
    (LateSign.size n).le (by omega) g).mp (real_hidden n balance.2)
  apply (LastWindow.dichotomy (SignWindow.clock h u) (opposite h u) (SignWindow.mirror h u)
    (t:=n+1) (by simp [Index]) (by omega) (((predecessor n).gap _).mp g)).mpr
  rwa [← (predecessor n).product]

theorem example_clock (n : ℕ) :
    let V := phased n balanced Complex.I
    let v := ket (high n)
    BasisChange V ∧ dot v v = 1 ∧ (∀ m, Direction V v m ↔ 2*(n+2)-1 ≤ m) ∧
      (triangle (SignWindow.run V v) (n+1) (n+1)).im = -(balanced^(n+4)) := by
  have h := phased_unit n (by simp : Complex.normSq Complex.I = 1)
  have e := ready n
  have k : Equivalent (twisted n balanced balanced Complex.I) (start n)
      (phased n balanced Complex.I) (ket (high n)) := ⟨_,_,identification n _ _⟩
  have l := valid n balance.2 (by simp : Complex.normSq Complex.I = 1)
  obtain ⟨m,t⟩ := quarter_turn n balance.2 balance.1 balance.1
  have y := (LastWindow.threshold l (LateSign.ready n) (LateSign.size n) (by omega)).mp m
  refine ⟨h,e,(LastWindow.threshold h e (d:=n+2) (by simp) (by omega)).mpr
    ((k.witness _).mp y),?_⟩
  rw [← k.product,← path,t,← pow_add,show 2+(n+2)=n+4 by omega]

end ClockNetwork.ReturnTwist
