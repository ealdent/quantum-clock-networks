import Formal.ClockInterveneEvidenceMoments
import Formal.ClockInterveneBellCost

/-! A bank of N independent Bell pairs. The occupied total energies are twice a binomial count. Its variance fixes a uniform likelihood bound for every subsequent experiment. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
open Bridge
abbrev bell := Collective.BellLine.source

def bit (p : Pair) : ℕ := if p.1 then 1 else 0

theorem fair (f : Pair → ℝ) :
    ∑ i, f i * (bell i i).re =
      (f (false,false)+f (true,true))/2 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,bell,Collective.BellLine.source,
    pairDM,outer,PairTest.bell,sgn,scale_real,scale_sq]
  ring

theorem mean : ∑ i, ((bit i:ℝ)-1/2) * (bell i i).re = 0 := by
  rw [fair]
  norm_num [bit]

theorem spread : ∑ i, ((bit i:ℝ)-1/2)^2 * (bell i i).re = 1/4 := by
  rw [fair]
  norm_num [bit]

theorem present (x y : Pair) (h : bell x y ≠ 0) :
    west bellLaw x + east bellLaw x = 2 * (bit x:ℝ) := by
  have e : x.1 = x.2 := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> simp_all [bell,Collective.BellLine.source,pairDM,outer,PairTest.bell]
  simp [Bridge.west,Bridge.east,bellLaw,Collective.BellLine.config,Collective.BellLine.levels,bit,e]
  split <;> norm_num

variable [Fintype X]

def count (x : X → Pair) : Fin (Fintype.card X+1) := ⟨∑ i, bit (x i),by
  apply Nat.lt_succ_of_le
  simpa using sum_le_sum (s := univ) (f := fun i => bit (x i)) (g := fun _ => 1)
    (fun i _ => by dsimp [bit]; split <;> omega)⟩

def clockEnergy (X : Type) [Fintype X] := energySum X (west bellLaw) + energySum X (east bellLaw)

theorem occupied (x y : X → Pair) (h : series X bell x y ≠ 0) :
    clockEnergy X x = 2 * ((count x).val:ℝ) := by
  simp only [clockEnergy,Pi.add_apply,energySum,count,Nat.cast_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => present (x i) (y i) ?_
  exact fun z => h (prod_eq_zero (mem_univ i) z)

omit [Fintype X] in
theorem variance_count (X : Type) [Fintype X] [DecidableEq X] :
    moment (series X bell) (fun v => ((count v).val:ℝ)-Fintype.card X/2) =
      (Fintype.card X:ℝ)/4 := by
  have b : State bell := Collective.BellLine.normalized
  have p : Prob (fun i => (bell i i).re) :=
    ⟨fun _ => PairTest.diagonal _ b.gram _,normalized b⟩
  have h := add_variance X p (fun i => ((bit i:ℝ)-1/2)) mean
  have e (v : X → Pair) : (∑ i, ((bit (v i):ℝ)-1/2)) =
      ((count v).val:ℝ)-Fintype.card X/2 := by
    simp [count,sum_sub_distrib]
    ring
  simp only [e,spread] at h
  unfold moment
  simp only [populations X b]
  rw [h]
  ring

/- The separating experiment can be chosen after the stationary source.
The same source bounds every positive joint test, including ones with
arbitrary independent meter and command systems. -/
omit [Fintype X] in
theorem bell_bound (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] :
    ∃ S, State S ∧ Invariant (clockEnergy X) S ∧
      covers (series X bell) S (4 * Real.sqrt (Fintype.card X)) := by
  have h : 1 ≤ Real.sqrt (Fintype.card X) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos (α := X)
  rw [show 4 * Real.sqrt (Fintype.card X) = 8 * (Real.sqrt (Fintype.card X)/2) by ring]
  apply variance (series_state X Collective.BellLine.normalized) count
    (z := (Fintype.card X : ℝ)/2) _ (by linarith)
  · rw [variance_count,div_pow,Real.sq_sqrt (by positivity)]
    norm_num
  intro i j e a
  have a' : series X bell j i ≠ 0 := by
    intro b
    apply a
    rw [entry_symm (series_state X Collective.BellLine.normalized).gram i j,b,map_zero]
  rw [occupied i j a,occupied j i a',e]

end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
