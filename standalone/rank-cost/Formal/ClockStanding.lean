import Formal.ClockRegisterModel
import Formal.ClockReaderDirection

/-!
The two selected levels can be real standing waves of the actual
unrestricted wall Hamiltonian. The excited mode carries no preferred
winding. None of the degeneracies are split.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def ringOp (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] : Operator (Basis n q) where
  toFun := H
  map_add' u v := by
    funext x
    simpa only [one_mul] using Resonance.linear u v x 1 1
  map_smul' c v := by
    funext x
    simpa only [zero_mul,add_zero] using Resonance.linear v v x c 0

theorem ring_sym : SymmetricOp (ringOp n q) := Resonance.hermitian

variable (e : (n:ZMod q) ≠ 0)
theorem bright_energy : Eigen (ringOp n q) (1 + spacing n) (common e).h := by
  funext x
  change H (fun z => half * travel false n q z + half * travel true n q z) x =
    (↑(1+spacing n):ℂ) * (half*travel false n q x+half*travel true n q x)
  rw [Resonance.linear,(traveling false e).1,(traveling true e).1]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_one]
  ring

def standing (e : (n:ZMod q) ≠ 0) : Pair (ringOp n q) (spacing n) where
  toModes := common e
  base := by
    rw [Eigen,Complex.ofReal_one,one_smul]
    exact (stationary e).1
  excited := bright_energy e

theorem real_letter (b : Bool) (x : Basis n q) :
    conj (letter (standing e) b x) = letter (standing e) b x := by
  cases b
  · exact real_rest x e
  exact congrFun (real_bright e) x

theorem real_product {I : Type} [Fintype I] (a : I → Bool) (x : I → Basis n q) :
    conj (word (standing e) a x) = word (standing e) a x := by
  simp only [word,tensor,map_prod,real_letter]

variable (d : ℕ) [NeZero d]

theorem real_preparation (z : Bank d (Basis n q) × Bank d (Basis n q)) :
    conj (prepared (standing e) d z) = prepared (standing e) d z := by
  simp only [prepared,shared,expand,togetherFamily,left,right,pairWave,map_sum,map_mul,amp_real,
    real_product]

set_option synthInstance.maxSize 256 in
omit [NeZero d] in
theorem unrestricted : SymmetricOp (independentOp (copies (ringOp n q) (Slots d))) :=
  pair_sym _ (copies_sym _ ring_sym)

set_option synthInstance.maxSize 256 in
theorem physical_clock :
    weight (prepared (standing e) d) = 1 ∧
    Eigen (independentOp (copies (ringOp n q) (Slots d))) (total d (spacing n))
      (prepared (standing e) d) ∧
    DensityRun (copies (ringOp n q) (Slots d)) (densityB (standing e) d) ∧
    (∀ t, conditionedMatrix (readA (standing e) d) (prepared (standing e) d) t =
      densityB (standing e) d (tick (spacing n) t)) ∧
    (∀ t j, (readB (standing e) d).detector.outcome j
        ((readA (standing e) d).detector.post t (Function.curry (prepared (standing e) d))) =
      if t = j then 1/(d:ℂ) else 0) := by
  obtain ⟨a,b,_,c,_,k,_,_⟩ := synchronized (standing e) (d:=d) spacing_pos
  exact ⟨a,b,c,k,readings _⟩

end ClockNetwork.Register
