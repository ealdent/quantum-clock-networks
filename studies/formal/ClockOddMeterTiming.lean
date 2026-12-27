import Formal.ClockOddMeterPhysical

/-!
The same device attains the minimax value for each sign separately. Its only one-bit calibration is the sign of the first odd contribution to the curvature.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMeter
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)
open CycleProbe (omega)
open OddScore (link edge)
variable {Z : Type} [Fintype Z] {P Q : Operator Z} {ρ : Mat Z} {z : ℂ}

def calibrated (C : Model U) (x : X → ℂ) (k : ℕ) :=
  OddBend.coefficient (OddLag.weight C x) (center (OddLag.weight C x) C.F) k

def Equalized (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (M : Operator (Fin 3 → X × X)) (s : ℝ) :=
  ∀ t W, BasisChange W → rate C x d M t W = s ∧ 1-rate C x (-d) M t W = s

theorem calibrated_rate (e : dot x x = 1) (r : 0 < a * (edge (ShellSign.list C x d)).im) :
    Equalized C x d (device (X × X) a) (OddScore.points (edge (ShellSign.list C x d))) := by
  intro t W w
  rw [complementary C e a d t w,and_self,OddScore.points,device]
  split
  next h =>
    rw [formula C e d t w,abs_of_pos (pos_of_mul_pos_right r h.le)]
  next h =>
    have j := neg_of_mul_pos_right r (le_of_not_gt h)
    rw [flip C e d t w,formula C e d t w,abs_of_neg j]
    ring

theorem identity (C : Model U) (x : X → ℂ) (s u : ℝ) :
    edge (ShellSign.list C x ![0,u,s]) =
      OddBend.split (OddLag.weight C x) (center (OddLag.weight C x) C.F) s u := by
  have a : OddPower.dates (OddPower.three u (s-u)) 1 = ![0,u,s] := by
    funext i
    fin_cases i <;> simp [OddPower.dates,OddPower.three]
  rw [← a,← OddBend.translate,← OddPower.triple]
  rfl

theorem performance (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) (k+1)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u, 0 < u → u < s →
      Equalized C x ![0,u,s] (device (X × X) (calibrated C x k)) (OddBend.value C x s u) ∧
        1/2 < OddBend.value C x s u := by
  have w := OddLag.normalized C e
  have r : ¬ OddLag.Balanced C x := OddLag.first.mpr ⟨_,h⟩
  filter_upwards [OddBend.concave h w,OddBend.uniform e r] with s b y
  intro u l q
  refine ⟨?_,(y u l q).1⟩
  have j : OddBend.value C x s u = OddScore.points (edge (ShellSign.list C x ![0,u,s])) := by
    rw [OddBend.score,identity,OddScore.points]
  rw [j]
  apply calibrated_rate e
  rw [identity]
  exact OddBend.interior w b l q

end ClockNetwork.OddMeter
