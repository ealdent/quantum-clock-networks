import Formal.ClockTwinFamilyClosure

/-!
Any finite experiment with continuous responses passes to the preparation closure, with the same frames for the whole lottery. A symmetric limit defeats every such uniform comparison.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinFamily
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
open TwinMinimum (Query rate)
open OddTrial (limits)
open GridLaw (Safe dates)
open RayFrame (Normal)
variable {A : Type} {f : A → X → ℂ} {s₀ : ℝ}
variable {W R : Mat (X × X)}

omit [Fintype I] in
theorem inputs (C : Model U) (d : I → ℝ) (a : ℝ) (W : Mat (X × X)) :
    Continuous (fun x => ShellSign.inputs C x d a W) := by
  exact continuous_pi fun i => (continuous_apply (d i)).comp (OddPath.record C a W)

theorem payoff (C : Model U) (q : Query X X) (a b : ℝ) (W R : Mat (X × X)) :
    Continuous (fun x => q.payoff C x C x a b W R) := by
  have j (d : q.Left → ℝ) (l : q.Right → ℝ) :=
    q.continuous.comp ((inputs C d a W).prodMk (inputs C l b R))
  exact (((j q.left q.right).sub (j q.left (-q.right))).sub
    (j (-q.left) q.right)).add (j (-q.left) (-q.right))

theorem continuous_rate (C : Model U) (q : I → Query X X) (a b : ℝ) (W R : Mat (X × X)) :
    Continuous (fun x => rate q C x C x a b W R) :=
  continuous_const.add ((continuous_finset_sum _ fun i _ => payoff C (q i) a b W R).div_const _)

def Possible (C : Model U) (f : A → X → ℂ) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Query X X) (a b u : ℝ), (∀ i, (q i).cost ≤ n) ∧
    1/2 < u ∧ ∀ i W, Allowed (UnitaryClock.total C) W → ∀ R, Allowed (UnitaryClock.total C) R →
      u ≤ rate q C (f i) C (f i) a b W R

theorem passes (g : Possible C f n) (r : x ∈ limits f) : TwinMinimum.Possible C x C x n := by
  obtain ⟨I,h,q,a,b,u,size,d,w⟩ := g
  refine ⟨I,h,q,a,b,size,fun W j R l => d.trans_le ?_⟩
  exact extend (continuous_rate C q a b W R) (fun i => w i W j R l) r

theorem necessary (e : Normal f) (g : Possible C f n) : Clear C f := by
  intro x r
  have a : dot x x = 1 := OddTrial.normed e ⟨x,r⟩
  exact (TwinMinimum.lower a a (passes g r)).2.1

theorem cost [Nonempty A] (e : Normal f) (g : Possible C f n) : 6 ≤ n := by
  obtain ⟨i⟩ := ‹Nonempty A›
  exact (TwinMinimum.lower (e i) (e i) (passes g (subset_closure (Set.mem_range_self _)))).1

end ClockNetwork.TwinFamily
