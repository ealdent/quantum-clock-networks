import ClockFlow.MeterReady

/-! Exact finite implementation theorem, including the blank
apparatus and the choice of one definite-energy output register. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped ComplexConjugate ComplexOrder
variable {I L O : Type*}

def seed (L : Type*) (x : Option L) : ℝ :=
  match x with
  | none => 1
  | some _ => 0

def showTag (idle : O) (tag : L → O) (x : Option L) : O :=
  match x with
  | none => idle
  | some l => tag l

variable [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {K : L → Obs I} {e : I → ℝ} {cost : L → ℝ}

theorem prepared (h : Complete K) (t : Simple e cost K) :
    Ready e (zeroCost cost) (seed L) (apparatus K) := by
  have r := dilation h t
  refine ⟨?_,?_,r.1,r.2.2.1⟩
  · intro l; cases l <;> simp [seed]
  rw [Fintype.sum_option]
  simp [seed]

variable [DecidableEq O]

theorem direct (h : Complete K) (t : Simple e cost K) (tag : L → O) (idle : O) :
    reported (seed L) (apparatus K) (showTag idle tag) = table K tag := by
  have r := (dilation h t).2.2.2
  funext s
  ext x y : 1
  rw [reported,displayed,Fintype.sum_prod_type,Fintype.sum_option]
  simp [Fintype.sum_option,am,tap,seed,showTag,r.1,r.2,displayed]

variable [Fintype O] {D : O → Double I}

abbrev Register (e : I → ℝ) (O : Type*) := Option (Leg e O)

def levels (e : I → ℝ) (O : Type*) : Register e O → ℝ :=
  zeroCost (energyCost e)

set_option synthInstance.maxSize 512 in
theorem implementation (idle : O) :
    Instrument e D ↔ ∃ U : Obs (Register e O × I),
      Ready e (levels e O) (seed (Leg e O)) U ∧ U * U = 1 ∧
      reported (seed (Leg e O)) U (showTag idle (read e)) = D := by
  constructor
  · intro h
    obtain ⟨M,s,c,w⟩ := split_result h
    exact ⟨apparatus M,prepared c s,(dilation c s).2.1,(direct c s (read e) idle).trans w⟩
  rintro ⟨U,q,_,rfl⟩
  exact q.instrument _

end ClockFlow.Meter
