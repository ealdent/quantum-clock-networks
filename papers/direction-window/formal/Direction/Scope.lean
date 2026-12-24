import Direction.Corollaries
import Direction.Conservation

/-!
# Operational scope of the observation bounds

The window statements below allow any binary effect, including on repeated dates.
For three ports the same projective test attains the optimum in every frame and
commutes with the sum of three copies of any single local matrix. The final two
examples show why detectability in Lemma 6 and maximal delay in Theorem 3 matter.
-/
noncomputable section
open scoped Classical Matrix
namespace ClockNetwork.Observation
open Readout Register Apparatus BinaryStates
open UnitaryAverage (BasisChange)
variable {X I : Type} [Fintype X] [Fintype I]
variable {U : Mat X} {x : X → ℂ} {d : ℕ}

-- Theorem 1 in one implication. The premise is a win by a completely
-- unrestricted binary effect on an arbitrary finite list, with repeated
-- labels allowed. Conclusions concern the full window and every realization.
theorem arbitrary_schedule {J : I → ℕ} (h : BasisChange U) (e : dot x x = 1)
    (dim : Fintype.card X = d) (p : 2 ≤ d)
    (win : ∃ M : Operator (I → X), Effect M ∧ ∀ W, BasisChange W → 1/2 < RayFrame.chance M
      (SignWindow.run U x ∘ J) (SignWindow.run Uᴴ x ∘ J) W) :
    SignWindow.Direction U x (2*d-1) ∧
    ∀ C : UnitaryClock.Model U, ShellSign.window C x (2*d-1) := by
  obtain ⟨M,_,win⟩ := win
  have a : SignWindow.Direction U x (2*d-1) := by
    by_contra failed
    obtain ⟨W,q,k⟩ := SignWindow.arbitrary (SignWindow.clock h e)
      (SignWindow.opposite h e) dim.le p failed J M
    exact (win W q).not_ge k
  exact ⟨a,fun C => (ShellSign.integer C e _).mpr a⟩

local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)

-- All window sizes with the unrestricted win condition used in the paper.
def freeWindow (U : Mat X) (x : X → ℂ) (m : ℕ) :=
  ∃ M : Operator (Fin m → X), Effect M ∧ ∀ W, BasisChange W →
    1/2 < RayFrame.chance M (SignWindow.sectionOf (SignWindow.run U x) m)
      (SignWindow.sectionOf (SignWindow.run Uᴴ x) m) W

theorem exact_threshold (h : BasisChange U) (e : dot x x = 1)
    (dim : Fintype.card X = d) (p : 2 ≤ d) :
    (∀ m, freeWindow U x m ↔ 2*d-1 ≤ m) ↔
    LastWindow.Witness (SignWindow.run U x) (d-1) := by
  have eq (m : ℕ) : freeWindow U x m ↔ SignWindow.Direction U x m :=
    (SignWindow.effect h e m).symm
  simp only [eq]
  exact LastWindow.threshold h e dim p

end ClockNetwork.Observation
end

noncomputable section
open scoped Classical Matrix
namespace ClockNetwork.SharpEnergy
open Readout Register Apparatus BinaryStates
open UnitaryAverage (BasisChange)
open BinarySign (op mat)
open CycleProbe (turn cycle copies Three sector)
open CycleMaximum (chooseYes contest Matched)
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}

def additive (H : Mat X) : Mat (Three X) :=
  copies H 1 1 + copies 1 H 1 + copies 1 1 H

-- The same local matrix must be used at all three ports.
theorem conserved (H : Mat X) : Commute (additive H) (cycle X) := by
  have p : Function.Injective (@turn X) := Function.LeftInverse.injective
    (show Function.LeftInverse (fun x => turn (turn x)) (@turn X) from fun x => rfl)
  rw [ThreeSymmetry.turn_matrix]
  change _ * _ = _ * _
  ext i j
  obtain ⟨k,rfl⟩ := (Finite.surjective_of_injective p) j
  rw [UnitaryAverage.row,UnitaryAverage.column p]
  simp only [additive,copies,turn,Matrix.add_apply,Matrix.kroneckerMap_apply]
  ring

theorem all_energies (D : Mat (Three X)) (z : ℂ) (H : Mat X) :
    Commute (additive H) (chooseYes D z) := by
  have c := conserved H
  have s : Commute (additive H) (sector X z) :=
    (((Commute.one_right _).add_right (c.smul_right _)).add_right
      ((c.mul_right c).smul_right _)).smul_right _
  rw [chooseYes]
  split
  · exact s
  exact (Commute.one_right _).sub_right s

def Strong (D R : Mat (Three X)) (s : ℝ) :=
  (∃ T : Operator (Three X), Storage.Sharp T ∧ Effect T ∧
    (∀ H : Mat X, Commute (additive H) (mat T)) ∧
    ∀ W, BasisChange W → contest T D R W = s) ∧
  ∀ T, Effect T → ∃ W, BasisChange W ∧ contest T D R W ≤ s

theorem projective {D R : Mat (Three X)} (h : Matched (D-R)) :
    Strong D R ((1 + CycleMaximum.advantage (D-R))/2) := by
  obtain ⟨z,p,t⟩ := CycleMaximum.choose h
  have a := CycleMaximum.sharp (D-R) p
  refine ⟨⟨op (chooseYes (D-R) z),a,Storage.yes_effect a,?_,?_⟩,
    (CycleMaximum.optimum h).2⟩
  · intro H
    rw [BinarySign.matrix]
    exact all_energies _ _ _
  intro W w
  rw [CycleMaximum.value,CycleMaximum.attains h z w,t]

open LastSignal (inputs success)
open SignWindow (run)
theorem triple_all_H (h : BasisChange U) (e : dot x x = 1) (i j k : ℕ) :
    Strong (inputs (run U x) i j k) (inputs (run Uᴴ x) i j k)
      (success (run U x) i j k) := by
  have u := SignWindow.clock h e
  have v := SignWindow.opposite h e
  have r := SignWindow.mirror h e
  have p := FrameOrder.matched (LateSign.prepared u i) (LateSign.prepared u j)
    (LateSign.prepared u k) (LateSign.prepared v i) (LateSign.prepared v j)
    (LateSign.prepared v k) (LateSign.same_pairs r i j) (LateSign.same_pairs r j k)
    (LateSign.same_pairs r i k)
  have s := projective p
  have a := LateSign.prepared u
  have b := LateSign.prepared v
  simp only [CycleMaximum.size p,FrameOrder.change (a i) (a j) (a k) (b i) (b j) (b k),
    FrameOrder.geometry] at s
  change Strong _ _ (FrameOrder.value _) at s
  rw [LastSignal.phase,LastSignal.phase,LastSignal.reflected r,FrameOrder.imaginary_axis] at s
  exact s

end ClockNetwork.SharpEnergy
end

noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace ClockNetwork.ScopeExamples
open Readout Register Apparatus BinaryStates RayFrame
open UnitaryAverage (BasisChange)
open SignWindow (run lag Direction)
open LastSignal (signal mark success best)

theorem identity_example {X : Type} [Fintype X] {x : X → ℂ} (e : dot x x = 1) :
    BasisChange (1 : Mat X) ∧ lag (run 1 x) 1 = 1 ∧ ∀ n, ¬ Direction 1 x n := by
  refine ⟨by simp [BasisChange],by simpa [lag,run] using e,?_⟩
  intro n
  apply RayFrame.excludes
  exact ⟨1,by simp [BasisChange],fun i => by simp [CycleProbe.changeBasis]⟩

local instance (priority := 2000) : DecidableEq (Fin 6) :=
  fun i j => Classical.propDecidable (i=j)

def phases : Fin 6 → ℂ := ![1,1,1,Complex.I,1,1]
def step : Mat (Fin 6) := Matrix.diagonal phases
def start : Fin 6 → ℂ := ![1/2,1/2,1/2,1/2,0,0]

theorem is_unit : BasisChange step := by
  rw [BasisChange,step,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [phases,Complex.I_mul_I]

theorem is_normal : dot start start = 1 := by
  simp [dot,Fin.sum_univ_succ,start,map_ofNat]
  norm_num

theorem returns (k : ℕ) :
    lag (run step start) k = 3/4 + Complex.I^k /4 := by
  rw [lag,SignWindow.zero,run,step,Matrix.diagonal_pow]
  simp [dot,Fin.sum_univ_succ,Matrix.mulVec_diagonal,phases,start,map_ofNat]
  ring

theorem signal_at (k : ℕ) (h : Complex.I ^ k = Complex.I) :
    signal (run step start) 0 k (2*k) = 3/16 := by
  have q := LastSignal.center (SignWindow.clock is_unit is_normal) 0 k
  rw [zero_add,zero_add] at q
  rw [q,LateSign.triangle,returns,returns,← two_mul,pow_mul',h,Complex.I_sq]
  norm_num [Complex.div_re,Complex.div_im,Complex.mul_im,Complex.mul_re,Complex.sub_re,
    Complex.sub_im,Complex.normSq_apply]

theorem without_delay :
    BasisChange step ∧ dot start start = 1 ∧
    signal (run step start) 0 1 2 = 3/16 ∧
    signal (run step start) 0 5 10 = 3/16 ∧
    best 6 < success (run step start) 0 5 10 := by
  have a : signal (run step start) 0 1 2 = 3/16 := signal_at 1 (pow_one _)
  have b : signal (run step start) 0 5 10 = 3/16 :=
    signal_at 5 (by rw [show 5=2*2+1 by decide,pow_succ,pow_mul,Complex.I_sq];ring)
  refine ⟨is_unit,is_normal,a,b,?_⟩
  rw [best,success,b,LateSign.six]
  exact add_lt_add_left (div_lt_div_of_pos_right
    (show (27:ℝ)/256 < 3/16 by norm_num) (by positivity : 0 < Real.sqrt 3)) _

theorem earlier_wins : Direction step start 3 := by
  apply (SignWindow.test is_unit is_normal 3).mpr
  refine ⟨OddPower.turn,?_⟩
  have a := without_delay.2.2.1
  rw [signal,mark] at a
  rw [loopValue,Fin.prod_univ_three,show OddPower.turn 0=2 by decide,
    show OddPower.turn 1=0 by decide,show OddPower.turn 2=1 by decide]
  let f := run step start
  change (dot (f 2) (f 0) * dot (f 0) (f 1) * dot (f 1) (f 2)).im ≠ 0
  rw [mul_assoc,mul_comm (dot (f 2) (f 0))]
  exact abs_pos.mp (by rw [show f = run step start by rfl,a];norm_num)

end ClockNetwork.ScopeExamples
end
