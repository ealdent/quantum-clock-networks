import ModularTime.SignTree

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}

/-- Coefficient of a given number of reflections in a branch, with
the normalization of the actual post-measurement vector. -/
def piece (A : Lab J H) : List (J × Bool) → ℕ → H →ₗ[ℝ] H
  | [], 0 => LinearMap.id
  | [], _+1 => 0
  | _::l, 0 => (1/2:ℝ) • piece A l 0
  | v::l, i+1 => (1/2:ℝ) • (piece A l (i+1) + sign v.2 •
      (piece A l i).comp (refl A v.1))

def output (A : Lab J H) : List (J × Bool) → H → H
  | [], x => x
  | v::l, x => output A l (A.ask v.1 v.2 x)

theorem part_high (A : Lab J H) (l : List (J × Bool)) (i : ℕ)
    (k : l.length < i) : piece A l i = 0 := by
  induction l generalizing i with
  | nil =>
    cases i
    · simp at k
    rfl
  | cons v l ih =>
    simp only [List.length_cons] at k
    cases i with
    | zero => omega
    | succ i =>
      rw [piece,ih _ (by omega),ih _ (by omega)]
      simp

theorem branches (A : Lab J H) (v : J × Bool) (x : H) :
    A.ask v.1 v.2 x = (1/2:ℝ) • (x + sign v.2 • refl A v.1 x) := by
  obtain ⟨j,b⟩ := v
  cases b <;> simp [Lab.ask,sign,refl_apply]
  module

theorem decompose (A : Lab J H) (l : List (J × Bool)) (x : H) :
    ∑ i ∈ range (l.length+1), piece A l i x = output A l x := by
  induction l generalizing x with
  | nil => simp [piece,output]
  | cons v l ih =>
    rw [List.length_cons,output,branches,← ih]
    simp only [map_smul,map_add,← Finset.smul_sum,Finset.sum_add_distrib]
    have h : ∑ i ∈ range (l.length+1), piece A l (i+1) x + piece A l 0 x =
        ∑ i ∈ range (l.length+1), piece A l i x := by
      rw [← sum_range_succ' (fun i => piece A l i x),sum_range_succ,
        part_high A l (l.length+1) (by omega),LinearMap.zero_apply,add_zero]
    rw [sum_range_succ' (fun i => piece A (v::l) i x)]
    simp only [piece,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
      ← Finset.smul_sum,Finset.sum_add_distrib]
    rw [← h]
    module

variable {n : ℕ}
theorem decompose_tree (A : Lab J H) (p : Policy J n) (h : History n) (x : H) :
    ∑ i ∈ range (n+1), piece A (itinerary p h) i x = output A (itinerary p h) x := by
  simpa only [itinerary_length] using decompose A (itinerary p h) x

end ModularTime.Horizon

