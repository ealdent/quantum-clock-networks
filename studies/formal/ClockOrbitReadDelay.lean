import Formal.ClockOrbitReadProbability

/-!
Correct as if the opposite direction held. A wrong
label gives identity on all slots. A correct label doubles
the incoming phase. Choose a short delay so that two
distinct local energies always get distinct double phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

open ToneRead (spin signed)

def doublePhase (s : ℝ) (f : Bool) (x : ℝ) := spin (2 * x * signed f s)

omit [Fintype I] [Fintype Z] in
theorem undo (F : Z → ℝ) (a : I → ℝ) (f : Bool) (k : I) (i : Z) :
    schedule F a f 1 k i * schedule F a (!f) 1 k i = 1 := by
  have h : signed (!f) (a k) = -signed f (a k) := by cases f <;> simp [signed]
  simp only [schedule,Pi.one_apply,one_mul,h,mul_neg,← ToneRead.add,add_neg_cancel]
  simp [spin,rotation]

omit [Fintype I] [Fintype Z] in
theorem twice (F : Z → ℝ) (a : I → ℝ) (f : Bool) (k : I) (i : Z) :
    schedule F a f 1 k i * schedule F a f 1 k i = doublePhase (a k) f (F i) := by
  simp only [schedule,Pi.one_apply,one_mul,doublePhase,← ToneRead.add]
  congr 1;ring

theorem nonzero (s : ℝ) (f : Bool) (x : ℝ) : doublePhase s f x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [doublePhase,ToneRead.unit];exact one_ne_zero)

theorem separate {a x y : ℝ} (d : Real.sin ((x-y)*a) ≠ 0) :
    spin (2*x*a) ≠ spin (2*y*a) := by
  intro h
  have p := congrArg (fun z => z * spin (-(x+y)*a)) h
  dsimp only at p
  rw [← ToneRead.add,← ToneRead.add,show 2*x*a+-(x+y)*a = (x-y)*a by ring,
    show 2*y*a+-(x+y)*a = -((x-y)*a) by ring] at p
  have l := congrArg Complex.im p
  rw [(ToneRead.components _).2,(ToneRead.components _).2,Real.sin_neg] at l
  exact d (by linarith)

omit [Fintype Z] in
theorem separates (h : ExchangeRead.Short F s) (e : F i ≠ F j) (f : Bool) :
    doublePhase s f (F i) ≠ doublePhase s f (F j) := by
  apply separate
  have u := ExchangeRead.active h i j e
  rw [ExchangeRead.angle] at u
  cases f <;> simp [signed,u]

end ClockNetwork.OrbitRead
