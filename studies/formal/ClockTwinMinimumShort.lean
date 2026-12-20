import Formal.ClockTwinMinimumEffect

/-!
For every asymmetric finite energy law one calibration works for all sufficiently short increasing three-date schedules. The middle reading may approach either end.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open RelativeClock (Order parity mark Ports success)
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {n : ℕ} {δ : ℝ}

def Short (δ : ℝ) (d : Fin 3 → ℝ) :=
  ∃ u s : ℝ, 0 < u ∧ u < s ∧ s ≤ δ ∧ d = ![0,u,s]

theorem stable (e : dot x x = 1) (k : ¬ OddLag.Balanced C x) :
    ∃ a δ : ℝ, 0 < δ ∧ ∀ d, Short δ d →
      mark C x d ≠ 0 ∧ RelativeClock.reader C x d = OddMeter.device (X × X) a := by
  obtain ⟨i,h⟩ := OddLag.first.mp k
  have w := OddLag.normalized C e
  have b := (OddLag.range h (OddLag.centered C.F w)).1
  obtain _|j := i
  · omega
  obtain ⟨δ,p,r⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (OddBend.concave h w)
  let a := OddMeter.calibrated C x j
  refine ⟨a,δ,p,?_⟩
  rintro _ ⟨u,s,o,q,l,rfl⟩
  have z : 0 < a * mark C x ![0,u,s] := by
    rw [RelativeClock.mark,OddMeter.identity]
    exact OddBend.interior w (r (show s ∈ Set.Ioc 0 δ from ⟨o.trans q,l⟩)) o q
  refine ⟨right_ne_zero_of_mul z.ne',OddMeter.bit _ _ _ ?_⟩
  exact ⟨fun i => pos_of_mul_pos_left z i.le,fun i => pos_of_mul_pos_right z i.le⟩

def Six (C : Model U) (x : X → ℂ) (B : Model V) (y : Y → ℂ) :=
  ∃ δ > (0:ℝ), ∃ T, RelativeClock.fits (X:=X) (Y:=Y) T ∧
    ∀ d, Short δ d → ∀ l, Short δ l → ∀ p q, parity p = parity q →
      ∀ t W, BasisChange W → ∀ s R, BasisChange R → ∀ a b,
        1/2 < success T C x d p t W B y l q s R a b ∧
        success T C x d p t W B y l q s R a b = RelativeClock.value C x d B y l

theorem six (e : dot x x = 1) (h : dot y y = 1)
    (k : ¬ OddLag.Balanced C x) (j : ¬ OddLag.Balanced B y) : Six C x B y := by
  obtain ⟨a,ε,u,g⟩ := stable e k
  obtain ⟨b,δ,v,r⟩ := stable h j
  have p := OddMeter.fits (X × X) a
  have q := OddMeter.fits (Y × Y) b
  refine ⟨min ε δ,lt_min u v,ParityRead.agree (OddMeter.device _ a) (OddMeter.device _ b),
    ⟨ParityRead.valid p.1 q.1,fun F H => ParityRead.conserve (p.2 F) (q.2 H)⟩,?_⟩
  rintro d ⟨i,s,l,w,z,y₁⟩ f ⟨i',s',l',w',z',y₂⟩ P Q o t W U t' R V m n
  obtain ⟨A,D⟩ := g d ⟨i,s,l,w,(le_min_iff.mp z).1,y₁⟩
  obtain ⟨K,L⟩ := r f ⟨i',s',l',w',(le_min_iff.mp z').2,y₂⟩
  rw [← D,← L]
  have z := RelativeClock.aligned C e d B h f P Q o m n t t' U V
  exact ⟨((RelativeClock.criterion C x d B y f).mpr ⟨A,K⟩).trans_eq z.symm,z⟩

end ClockNetwork.TwinMinimum
