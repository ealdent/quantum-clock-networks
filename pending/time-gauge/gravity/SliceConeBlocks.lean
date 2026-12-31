import SliceConeClassification

/-! # Sharp geometry events and the exact classification with duplicate labels -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair Ensemble
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : ι → Op E} {F : ι → Frame} {i j i₀ : ι} {z : Jet} {h : ℝ}
  {l : Cov}

/-- A union of full classes of indistinguishable normal fields. -/
def Saturated (F : ι → Frame) (S : Finset ι) : Prop :=
  ∀ i j, Label F i = Label F j → i ∈ S → j ∈ S

open Classical in
def fiber (F : ι → Frame) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => Label F i = Label F j)

omit [CompleteSpace E] in
theorem mem_fiber : j ∈ fiber F i ↔ Label F i = Label F j := by
  classical
  simp [fiber]

omit [CompleteSpace E] in
theorem saturated_fiber (F : ι → Frame) (i : ι) : Saturated F (fiber F i) :=
  fun _ _ h hi => mem_fiber.mpr ((mem_fiber.mp hi).trans h)

omit [Fintype ι] [CompleteSpace E] in
theorem Compatible.separated (ho : Compatible F P) {S : Finset ι} (hs : Saturated F S)
    (hi : i ∈ S) (hj : j ∉ S) : P i * P j = 0 := by
  by_contra hn
  exact hj (hs i j (ho i j hn) hi)

theorem event_iff (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) (ht : ∑ i, P i = 1)
    (S : Finset ι) :
    let Q := ∑ i ∈ S, P i
    Q * Q = Q ↔ ∀ i ∈ S, ∀ j ∉ S, P i * P j = 0 := by
  classical
  have he := variance_iff (S := S) (r := fun _ => 1) ha hp ht
  simp only [one_pow,weighted,Complex.ofReal_one,one_smul] at he
  dsimp only
  rw [he]
  constructor
  · intro h i hi j hj
    exact h i j (by simp [masked,hi,hj])
  · intro h i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · exact False.elim (hij (by simp [masked,hi,hj]))
    · exact h i hi j hj
    · exact flip_pair ha (h j hj i hi)
    · exact False.elim (hij (by simp [masked,hi,hj]))

theorem sharp_event (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) (he : Exact F i₀ P h) {S : Finset ι}
    (hs : Saturated F S) :
    (∑ i ∈ S, P i) * (∑ i ∈ S, P i) = ∑ i ∈ S, P i :=
  (event_iff ha hp ht S).mpr
    (fun _ hi _ hj => ((exact_iff ha hp ht hh).mp he).separated hs hi hj)

theorem grouped (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    Exact F i₀ P h ↔ ∀ i, (∑ j ∈ fiber F i, P j) * (∑ j ∈ fiber F i, P j) =
      ∑ j ∈ fiber F i, P j := by
  refine ⟨fun he i => sharp_event ha hp ht hh he (saturated_fiber F i),?_⟩
  intro hs
  apply (exact_iff ha hp ht hh).mpr
  intro i j hn
  by_contra he
  exact hn ((event_iff ha hp ht _).mp (hs i) i (mem_fiber.mpr rfl) j (mt mem_fiber.mp he))
#print axioms mem_fiber
#print axioms saturated_fiber
#print axioms Compatible.separated
#print axioms event_iff
#print axioms sharp_event
#print axioms grouped

end Cone

end ADM.Slice
