import Formal.ClockInterveneActivation

/-! An equal superposition of both sites low and both high. Its only changes are the two directions along a line, and zero. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Collective
open scoped Classical
variable {A B C D : Type}
namespace BellLine

def levels (p : ℝ) (b : Bool) := if b then p else 0
def source := pairDM false false
def along (p : ℝ) : Vector := (p,p)
def config (p q : ℝ) : Laws Bool Bool Bool Bool :=
  ⟨levels p,levels p,levels q,levels q⟩
theorem normalized : State source := pair_state false false

theorem up (p : ℝ) : along p ∈ moves (levels p) (levels p) source := by
  refine ⟨(false,false),(true,true),?_,?_⟩
  · norm_num [source,pairDM,outer,bell,sgn,scale_real,scale_sq]
  simp [levels,along,move]

theorem steps {p : ℝ} {v : Vector} (h : v ∈ moves (levels p) (levels p) source) :
    ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ v = along (k*p) := by
  obtain ⟨⟨i,j⟩,⟨r,s⟩,e,rfl⟩ := h
  have a : i = j := by
    by_contra d
    cases i <;> cases j <;> simp_all [source,pairDM,outer,bell]
  have b : r = s := by
    by_contra d
    cases r <;> cases s <;> simp_all [source,pairDM,outer,bell]
  subst j s
  cases i <;> cases r
  · exact ⟨0,by norm_num,by norm_num,by simp [move,levels,along]⟩
  · exact ⟨1,by norm_num,by norm_num,by simp [move,levels,along]⟩
  · exact ⟨-1,by norm_num,by norm_num,by simp [move,levels,along]⟩
  exact ⟨0,by norm_num,by norm_num,by simp [move,levels,along]⟩

theorem number {p : ℝ} {v : Vector} {n : ℕ} (h : v ∈ reaches (levels p) (levels p) source n) :
    ∃ k : ℤ, k.natAbs ≤ n ∧ v = along (k*p) := by
  obtain ⟨f,g,rfl⟩ := (reachable _ _ _ _ _).mp h
  choose k a b c using fun i => steps (g i)
  refine ⟨∑ i, k i,?_,?_⟩
  · have m : -(n:ℤ) ≤ ∑ i, k i := by
      simpa using (sum_le_sum (s := univ) (fun i _ => a i))
    have w : (∑ i, k i) ≤ (n:ℤ) := by
      simpa using (sum_le_sum (s := univ) (fun i _ => b i))
    omega
  simp only [c,along,← prod_mk_sum,← sum_mul,Int.cast_sum]

theorem use (p : ℝ) {k n : ℕ} (h : k ≤ n) :
    along (k*p) ∈ reaches (levels p) (levels p) source n := by
  refine grow normalized (p := k) ?_ h
  rw [reachable]
  refine ⟨fun _ => along p,fun _ => up p,?_⟩
  simp [along,Prod.smul_mk,nsmul_eq_mul]
end BellLine
end Collective

end ClockNetwork.Intervene.Visibility
