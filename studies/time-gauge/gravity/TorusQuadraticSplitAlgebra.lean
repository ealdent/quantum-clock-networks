import TorusFluctUnitRest
/-! Commuting complementary mode algebras on the entire countable Fock space. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral)
open Fluct (E seat seats_cover count_seat E_basis E_adjoint E_coord)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace SlotAlgebra
variable {A B : Space →L[ℂ] Space} {p : AllMode → Prop} {i : AllMode}

def fixes (A : Space →L[ℂ] Space) (i : AllMode) :=
  ∀ n m : ℕ, Commute A (Fluct.E i n m)

def entry (A : Space →L[ℂ] Space) (μ ν : AllOcc) := A (basis AllMode ν) μ

private theorem same_count (h : fixes A i) (μ ν : AllOcc)
    (he : entry A μ ν ≠ 0) : μ.count i = ν.count i := by
  obtain ⟨k,r,rfl⟩ := seats_cover i μ
  obtain ⟨m,s,rfl⟩ := seats_cover i ν
  rw [count_seat,count_seat]
  by_contra hk
  apply he
  have hE := congrArg (fun W : Space →L[ℂ] Space =>
    W (basis AllMode (seat i m s)) (seat i k r)) (h m m).eq
  simp only [ContinuousLinearMap.mul_apply,E_basis,E_coord,if_neg hk] at hE
  exact hE

private theorem cons_entry (h : fixes A i) (μ ν : AllOcc) (hk : μ.count i = ν.count i) :
    entry A (i ::ₘ μ) (i ::ₘ ν) = entry A μ ν := by
  obtain ⟨k,r,rfl⟩ := seats_cover i μ
  obtain ⟨m,s,rfl⟩ := seats_cover i ν
  rw [count_seat,count_seat] at hk
  subst m
  have hE := congrArg (fun W : Space →L[ℂ] Space =>
    W (basis AllMode (seat i k s)) (seat i (k+1) r)) (h (k+1) k).eq
  simp only [ContinuousLinearMap.mul_apply,E_basis,E_coord] at hE
  rw [← Fluct.seat_succ,← Fluct.seat_succ]
  exact hE

private theorem tail_entry (h : ∀ i, p i → fixes A i) (a b d : AllOcc)
    (ha : ∀ i ∈ a, p i) (hb : ∀ i ∈ b, ¬ p i) (hd : ∀ i ∈ d, ¬ p i) :
    entry A (a+b) (a+d) = entry A b d := by
  induction a using Multiset.induction_on with
  | empty => rw [zero_add,zero_add]
  | cons i a ih =>
    have hi := ha i (Multiset.mem_cons_self _ _)
    rw [Multiset.cons_add,Multiset.cons_add,cons_entry (h i hi)]
    · exact ih fun j hj => ha j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.count_add,Multiset.count_add,
      Multiset.count_eq_zero_of_notMem (show i ∉ b from fun h => hb i h hi),
      Multiset.count_eq_zero_of_notMem (show i ∉ d from fun h => hd i h hi)]

private theorem product_entry (hA : ∀ i, p i → fixes A i) (hB : ∀ i, ¬ p i → fixes B i)
    (a b c d : AllOcc) (ha : ∀ i ∈ a, p i) (hb : ∀ i ∈ b, ¬ p i)
    (hc : ∀ i ∈ c, p i) (hd : ∀ i ∈ d, ¬ p i) :
    entry (A*B) (a+b) (c+d) = entry B a c * entry A b d := by
  have hs : HasSum (fun μ => entry B μ (c+d) * entry A (a+b) μ)
      (entry (A*B) (a+b) (c+d)) := by
    rw [entry,ContinuousLinearMap.mul_apply,← basis_left]
    refine ((innerSL ℂ (basis AllMode (a+b))).hasSum (A.hasSum
      ((basis AllMode).hasSum_repr (B (basis AllMode (c+d)))))).congr_fun ?_
    intro μ
    simp only [innerSL_apply,map_smul,smul_eq_mul,HilbertBasis.repr_apply_apply,
      basis_left,entry]
  have hz (μ : AllOcc) (hm : μ ≠ a+d) :
      entry B μ (c+d) * entry A (a+b) μ = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    apply hm
    refine Multiset.ext.mpr fun i => ?_
    by_cases hp : p i
    · rw [← same_count (hA i hp) _ _ h₂,Multiset.count_add,Multiset.count_add,
        Multiset.count_eq_zero_of_notMem (show i ∉ b from fun h => hb i h hp),
        Multiset.count_eq_zero_of_notMem (show i ∉ d from fun h => hd i h hp)]
    rw [same_count (hB i hp) _ _ h₁,Multiset.count_add,Multiset.count_add,
      Multiset.count_eq_zero_of_notMem (show i ∉ c from fun h => hp (hc i h)),
      Multiset.count_eq_zero_of_notMem (show i ∉ a from fun h => hp (ha i h))]
  rw [← hs.tsum_eq,tsum_eq_single (a+d) hz,tail_entry hA a b d ha hb hd]
  rw [add_comm a d,add_comm c d,tail_entry hB d a c hd (fun i h => not_not.mpr (ha i h))
    (fun i h => not_not.mpr (hc i h))]

/-- No finiteness of the partition is needed. All operators are bounded, so
the matrix-coefficient calculation determines equality on the whole space. -/
theorem commute (p : AllMode → Prop)
    (hA : ∀ i, p i → fixes A i) (hB : ∀ i, ¬ p i → fixes B i) : Commute A B := by
  classical
  refine Fluct.on_seats (.inl 0) (fun k r => ?_)
  apply lp.ext
  funext μ
  let ν := seat (.inl 0) k r
  change entry (A*B) μ ν = entry (B*A) μ ν
  let f (μ : AllOcc) := μ.filter p
  let g (μ : AllOcc) := μ.filter (fun i => ¬ p i)
  have hf (μ : AllOcc) (i) (hi : i ∈ f μ) : p i := (Multiset.mem_filter.mp hi).2
  have hg (μ : AllOcc) (i) (hi : i ∈ g μ) : ¬ p i := (Multiset.mem_filter.mp hi).2
  have hu (μ : AllOcc) : f μ + g μ = μ := Multiset.filter_add_not p μ
  have hv (μ : AllOcc) : g μ + f μ = μ := (add_comm _ _).trans (hu μ)
  have h₁ := product_entry hA hB _ _ _ _ (hf μ) (hg μ) (hf ν) (hg ν)
  have hA' (i) (h : ¬ ¬ p i) := hA i (not_not.mp h)
  have hf' (μ : AllOcc) (i) (hi : i ∈ f μ) : ¬ ¬ p i := not_not.mpr (hf μ i hi)
  have h₂ := product_entry hB hA' _ _ _ _ (hg μ) (hf' μ) (hg ν) (hf' ν)
  rw [hu,hu] at h₁
  rw [hv,hv] at h₂
  rw [h₁,h₂,mul_comm]

#print axioms commute
end SlotAlgebra

end ADM.Quantum.Osgood.Quadratic
