import Formal.ClockStorageLaw

/-!
Choose a reference energy basis and sum the probability of each
shifted event, without deleting any repeated eigenvectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection
variable (r : Reference Y) (B : Reservoir.Basis r.law I)
def atom (i : I) := component B r.state i
def law : Law I where
  level := B.energy
  prob i := Complex.normSq (atom r B i)
  nonneg i := Complex.normSq_nonneg _
  total := by
    change weight (component B r.state) = 1
    apply Complex.ofReal_injective
    rw [← dot_self,Reservoir.parseval,dot_self,r.normalized]

variable (A : Set ℝ) (x : ℝ)
def keep (i : I) := if (law r B).takes A x i then atom r B i else 0
def slice := synth B (keep r B A x)

theorem probability :
    weight (slice r B A x) = (law r B).mass A x := by
  rw [slice,norm_synth,weight,Law.mass]
  refine sum_congr rfl fun i _ => ?_
  rw [keep]
  split
  · rfl
  exact map_zero _

theorem overlap :
    dot r.state (slice r B A x) = ((law r B).mass A x:ℂ) := by
  have h : dot r.state (slice r B A x) = dot (component B r.state) (keep r B A x) := by
    rw [← unitary B,Reservoir.decode];rfl
  rw [h,dot,Law.mass,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [keep]
  split
  · exact Complex.normSq_eq_conj_mul_self.symm
  simp

theorem opposite :
    dot (slice r B A x) r.state = ((law r B).mass A x:ℂ) := by
  rw [← dual,overlap,Complex.conj_ofReal]

end ClockNetwork.Storage
