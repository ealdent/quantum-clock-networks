import Formal.ClockInterveneBorn

/-!
Stationarity under a specified finite Hamiltonian in its eigenbasis.
Removing only cross-energy coherences needs no larger physical space.
The auxiliary index in a Gram decomposition certifies positivity, and is
not a register made available to any participant.
-/
noncomputable section
namespace ClockNetwork.Intervene.Sector
open scoped ComplexConjugate
open Complex Finset

abbrev Table (X : Type) := X → X → ℂ

variable {X P : Type}

def total [Fintype X] (ρ : Table X) := ∑ i, ρ i i
def weight [Fintype X] (ρ F : Table X) := ∑ i, ∑ j, ρ i j * F j i

/-- A normalized density matrix specified through any finite purification. -/
structure State [Fintype X] (ρ : Table X) : Prop where
  one : total ρ = 1
  gram : ∃ (D : Type) (_ : Fintype D) (v : X → D → ℂ),
    ∀ i j, ρ i j = ∑ k, v i k * conj (v j k)

def Invariant (H : X → ℝ) (ρ : Table X) := ∀ i j, H i ≠ H j → ρ i j = 0

def cut (H : X → ℝ) (ρ : Table X) : Table X :=
  fun i j => if H i = H j then ρ i j else 0

theorem fixed (H : X → ℝ) (ρ : Table X) : Invariant H (cut H ρ) := by
  intro i j h
  simp [cut,h]

theorem cut_eq {H : X → ℝ} {ρ : Table X} (h : Invariant H ρ) :
    cut H ρ = ρ := by
  funext i j
  by_cases e : H i = H j <;> simp [cut,e]
  exact (h i j e).symm

theorem commutation (H : X → ℝ) (ρ : Table X) :
    Invariant H ρ ↔ ∀ i j, (H i : ℂ)*ρ i j = ρ i j*(H j : ℂ) := by
  constructor
  · intro h i j
    by_cases e : H i = H j
    · rw [e,mul_comm]
    rw [h i j e,mul_zero,zero_mul]
  · intro h i j e
    have a := h i j
    rw [mul_comm (ρ i j)] at a
    by_contra g
    exact e (ofReal_injective (mul_right_cancel₀ g a))

theorem cut_total [Fintype X] (H : X → ℝ) (ρ : Table X) :
    total (cut H ρ) = total ρ := by simp [total, cut]

/-- Tag each purifying component by the energy of its row. Equal-energy
off-diagonal entries, including relational coherence, survive intact. -/
theorem cut_state [Fintype X] (H : X → ℝ) {ρ : Table X} (s : State ρ) :
    State (cut H ρ) := by
  classical
  obtain ⟨D,inst,v,h⟩ := s.gram
  let tag (i : X) : Set.range H := ⟨H i,i,rfl⟩
  let w (i : X) (a : D × Set.range H) := if a.2 = tag i then v i a.1 else 0
  refine ⟨(cut_total H ρ).trans s.one, D × Set.range H, inferInstance, w, ?_⟩
  intro i j
  rw [Fintype.sum_prod_type]
  simp only [w, apply_ite (⇑(conj : ℂ →+* ℂ)), map_zero, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true]
  by_cases e : H i = H j
  · have eq : tag i = tag j := Subtype.ext e
    simp [cut,e,eq,h]
  have ne : tag i ≠ tag j := fun eq => e (congrArg Subtype.val eq)
  simp [cut,e,ne]

theorem invariant_read [Fintype X] {H : X → ℝ} {F : Table X} (f : Invariant H F)
    (ρ : Table X) : weight (cut H ρ) F = weight ρ F := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : H i = H j
  · simp [cut,e]
  rw [f j i (Ne.symm e), mul_zero, mul_zero]

/-- Independent settings, including a whole tuple of fresh draws, have
a common energy. Their distribution and independence survive pinching. -/
def withProgram (ρ : Table X) (σ : Table P) : Table (X × P) :=
  fun i j => ρ i.1 j.1 * σ i.2 j.2

theorem fresh (H : X → ℝ) (ρ : Table X) (σ : Table P) :
    cut (fun i : X × P => H i.1) (withProgram ρ σ) =
    withProgram (cut H ρ) σ := by
  funext i j
  simp only [cut, withProgram]
  split <;> simp

end ClockNetwork.Intervene.Sector
