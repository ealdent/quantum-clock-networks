import Formal.ClockSliceReadRank
import Formal.ClockBandDetuneOrigins

/-!
Lift the physical signed-delay experiment to a pair of phase profiles on the tensor power. A common shift has frequency equal to the sum of slot energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TimeRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}
variable {k l : I} {X Y : I → Z} {U : Bool → Operator (I → Z)}
variable {K : (Z → ℂ) → Prop} {A : Finset (I → Z)}


def profile (F : Z → ℝ) (a : I → ℝ) (f : Bool) :=
  Batch.phase (schedule F a f 1)

def ratio (F : Z → ℝ) (a : I → ℝ) :=
  profile F a true / profile F a false

omit [Fintype Z] in
theorem unit (F : Z → ℝ) (a : I → ℝ) (f : Bool) :
    UnitPhases (profile F a f) :=
  Batch.norm (Batch.unit F a f (fun _ => norm_one))

omit [Fintype Z] in
theorem combine (F : Z → ℝ) (a : I → ℝ) (t : ℝ) (f : Bool) :
    Batch.phase (schedule F a f (ExchangeRead.phase F t)) =
      Batch.start (PhaseDrift.frequency F) t (profile F a f) := by
  funext x
  rw [OrbitRead.phases,Batch.start,Pi.mul_apply,mul_comm]
  simp only [profile,OrbitRead.tag,ExchangeRead.phase,PhaseDrift.frequency,sum_mul,spin_sum]

theorem lift (M : Operator (I → Z)) (F : Z → ℝ) (ρ : Mat Z)
    (a : I → ℝ) (f : Bool) (t : ℝ) :
    Batch.chance M F ρ a (ExchangeRead.phase F t) f =
      SliceRead.chance M (PhaseDrift.frequency F) (plain ρ I) (profile F a f) t := by
  rw [Batch.chance,Batch.input,combine,SliceRead.chance]

omit [Fintype Z] in
theorem doubled (F : Z → ℝ) (a : I → ℝ) (x : I → Z) :
    ratio F a x = ∏ k, doublePhase (a k) true (F (x k)) := by
  have e : profile F a true x * profile F a false x = 1 := by
    rw [profile,profile,Batch.phase,Batch.phase,← prod_mul_distrib]
    exact prod_eq_one (fun k _ => OrbitRead.undo F a true k (x k))
  have p : profile F a true x * profile F a true x =
      ∏ k, doublePhase (a k) true (F (x k)) := by
    rw [profile,Batch.phase,← prod_mul_distrib]
    exact prod_congr rfl fun k _ => twice ..
  rw [ratio,Pi.div_apply,← p,div_eq_iff (SliceRead.nz (unit F a false) x),mul_assoc,e,mul_one]

end ClockNetwork.TimeRead
