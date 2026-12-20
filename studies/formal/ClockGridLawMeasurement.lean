import Formal.ClockGridLawSchedule

/-!
Each adjacent cycle is available using the same two fixed conserved binary meters at every grid spacing, origin and common basis. Reversing the dates reads the reflected law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (center)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}
open UnitaryClock (Model)
open UnitaryAverage (BasisChange)
open BinaryStates Selection
open RelativeClock (mark)
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ} {a s : ℝ}
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

def rates (C : Model U) (x : X → ℂ) (t a : ℝ) (W : Mat (X × X)) (k : ℕ) (b : Bool) :=
  OddMeter.rate C x (dates t k) (OddProbe.meter (X × X) b) a W

theorem physical (C : Model U) (e : dot x x = 1) (t a : ℝ) {W : Mat (X × X)}
    (w : BasisChange W) (k : ℕ) :
    rates C x t a W k = OddProbe.target (profile (OddLag.weight C x) C.F t k) := by
  funext b
  cases b
  · have h := ShellSign.normal (UnitaryClock.encoded C) (ShellSign.prepared C e (dates t k))
    rw [rates,OddMeter.rate,ShellSign.underlying,OddProbe.meter,if_neg Bool.false_ne_true,
      OddMeter.read h (UnitaryAverage.compose w (UnitaryClock.shift _ _)),
      CycleProbe.real_part (OddScore.available h _) (OddScore.available h _)
        (OddScore.available h _),OddScore.phase,OddScore.edge,
      ShellSign.loop (UnitaryClock.encoded C)]
    change (1+2*(OddScore.edge (ShellSign.list C x (dates t k))).re)/3 = _
    rw [edge]
    rfl
  rw [rates,OddProbe.meter,if_pos rfl,OddMeter.formula C e _ _ w,edge]
  rfl

theorem reverse (p f : X → ℝ) (t : ℝ) (k : ℕ) :
    profile p f (-t) k = profile p (-f) t k := by
  simp only [profile,cycle,spectrum,OddLag.wave,mul_neg,Pi.neg_apply,neg_mul]

theorem same (C : Model U) (e : dot x x = 1) (B : Model V) (d : dot y y = 1)
    (a s : ℝ) {W : Mat (X × X)} {R : Mat (Y × Y)} (w : BasisChange W) (v : BasisChange R)
    (b : 0 < n) (c : Fintype.card X + Fintype.card Y ≤ 2*n+1) (h : Safe t n) :
    (∀ k < n, rates C x t a W k = rates B y t s R k) ↔ OddFlip.law C x = OddFlip.law B y := by
  simp only [physical C e _ _ w,physical B d _ _ v,OddProbe.identify]
  exact identification (OddLag.normalized C e) (OddLag.normalized B d) h.1 (OddLag.nonnegative C x)
    b (short C.bounded h) (near b (short B.bounded h)) c

theorem opposite (C : Model U) (e : dot x x = 1) (B : Model V) (d : dot y y = 1)
    (a s : ℝ) {W : Mat (X × X)} {R : Mat (Y × Y)} (w : BasisChange W) (v : BasisChange R)
    (b : 0 < n) (c : Fintype.card X + Fintype.card Y ≤ 2*n+1) (h : Safe t n) :
    (∀ k < n, rates C x t a W k = rates B y (-t) s R k) ↔
      ∀ u, OddFlip.law C x u = OddFlip.law B y (-u) := by
  simp only [physical C e _ _ w,physical B d _ _ v,OddProbe.identify,reverse]
  change Equal _ _ _ _ _ _ ↔ _
  rw [identification (OddLag.normalized C e) (OddLag.normalized B d) h.1 (OddLag.nonnegative C x)
    b (short C.bounded h) (negative (near b (short B.bounded h))) c,negate]
  simp only [OddFlip.law,OddFlip.levels,funext_iff,OddLag.mass,Pi.neg_apply,neg_eq_iff_eq_neg]

end ClockNetwork.GridLaw
