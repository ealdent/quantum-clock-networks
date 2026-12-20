import Formal.ClockBandFilterOverlap

/-!
The two conclusive outcomes and their complement
form a POVM. Any diagonal observable constant within
each window commutes with every outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {R : I → Path r → Z}


theorem device (p : 0 < r) (h : 4*r ≤ d) (g : Separate R) :
    Abstain.Device (test d R) := by
  have a (v : Z → ℂ) : mean (test d R true + test d R false) v =
      mean (test d R true) v + mean (test d R false) v := by
    rw [mean,LinearMap.add_apply,dot_add_r,Complex.add_re];rfl
  constructor
  · intro f
    refine ⟨self _,lower _,fun v => ?_⟩
    have b := all_windows p h g v
    have c (e : Bool) : 0 ≤ mean (test d R e) v := lower _ _
    cases f <;> linarith [c true,c false]
  refine ⟨?_,fun v => ?_,fun v => by rw [a];exact all_windows p h g v⟩
  · intro u v
    rw [LinearMap.add_apply,LinearMap.add_apply,dot_add_r,← dual v,dot_add_r,
      map_add,dual,dual]
    exact congrArg₂ (· + ·) (self _ u v) (self _ u v)
  rw [a]
  exact add_nonneg (lower _ _) (lower _ _)

def Respects (C : Z → ℂ) (M : Operator Z) := Commute (Matrix.diagonal C) (mat M)

omit [Fintype Z] [Fintype I] in
theorem window (d : ℕ) (R : I → Path r → Z) (f : Bool) (i : I) {x : Z}
    (u : kernel d R f i (Meter.ket x) ≠ 0) : ∃ a, x = R i a := by
  by_contra! g
  have b : Meter.ket x ∘ R i = 0 := by funext a;simp [Meter.ket,g a]
  apply u
  change amplitude d r f (Meter.ket x ∘ R i) = 0
  rw [b,map_zero]

theorem legal {C : Z → ℂ} (q : ∀ i a b, C (R i a) = C (R i b)) (d : ℕ) (f : Bool) :
    Respects C (test d R f) := by
  show _ * _ = _ * _
  ext x y : 1
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,test,matrix,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : kernel d R f i (Meter.ket x) = 0
  · rw [a,map_zero,mul_zero,mul_zero,zero_mul]
  by_cases b : kernel d R f i (Meter.ket y) = 0
  · rw [b,zero_mul,mul_zero,zero_mul]
  obtain ⟨a',rfl⟩ := window d R f i a
  obtain ⟨b',rfl⟩ := window d R f i b
  rw [q i a' b',mul_comm]

theorem laws {C : Z → ℂ} (q : ∀ i a b, C (R i a) = C (R i b)) (d : ℕ) (o : Option Bool) :
    Respects C (Abstain.record (test d R) o) := by
  cases o
  · exact Abstain.residual (legal q d true) (legal q d false)
  exact legal q d _

end ClockNetwork.BandFilter
