import Formal.ClockInterveneClassification

/-! Finite groups of identically prepared clock pairs or meter pairs. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Collective

open scoped Classical
variable {A B C D : Type}

/-- Joint preparations indexed first by site, with n copies per site. -/
abbrev Copies (A : Type) (n : ℕ) := Fin n → A

def many (n : ℕ) (h : A → ℝ) (x : Copies A n) := ∑ t, h (x t)
def pack {n : ℕ} (x : Copies A n × Copies B n) (t : Fin n) := (x.1 t,x.2 t)
def boxes (n : ℕ) : (Copies A n × Copies B n) ≃ (Fin n → A × B) where
  toFun := pack
  invFun x := (fun t => (x t).1,fun t => (x t).2)
  left_inv _ := rfl
  right_inv _ := rfl

def power (n : ℕ) (ρ : Table (A × B)) :
    Table (Copies A n × Copies B n) := fun x y => ∏ i, ρ (pack x i) (pack y i)

theorem power_state [Fintype A] [Fintype B] {ρ : Table (A × B)} (s : State ρ) (n : ℕ) :
    State (power n ρ) := by
  constructor
  · calc
      _ = ∑ x : Fin n → A × B, ∏ i, ρ (x i) (x i) :=
        Fintype.sum_equiv (boxes n) _ _ fun _ => rfl
      _ = ∏ _ : Fin n, total ρ :=
        (Fintype.prod_sum (fun (_ : Fin n) (k : A × B) => ρ k k)).symm
      _ = 1 := by simp [s.one]
  obtain ⟨P,f,v,g⟩ := s.gram
  refine ⟨Fin n → P,inferInstance,fun x d => ∏ i, v (pack x i) (d i),?_⟩
  intro x y
  simp only [power,g,map_prod,← prod_mul_distrib]
  exact Fintype.prod_sum (fun i p => v (pack x i) p * conj (v (pack y i) p))

/-- Local changes in energy use opposite signs on the two sides of a
clock-meter transition. Nonzero entries can be used in either direction. -/
abbrev Vector := ℝ × ℝ

def move (H : A → ℝ) (K : B → ℝ) (x y : A × B) : Vector :=
  (H y.1 - H x.1, K y.2 - K x.2)

def moves (H : A → ℝ) (K : B → ℝ) (ρ : Table (A × B)) : Set Vector :=
  {v | ∃ x y, ρ x y ≠ 0 ∧ move H K x y = v}

def reaches (H : A → ℝ) (K : B → ℝ) (ρ : Table (A × B)) (n : ℕ) :=
  moves (many n H) (many n K) (power n ρ)

theorem move_sum (H : A → ℝ) (K : B → ℝ) {n : ℕ} (x y : Copies A n × Copies B n) :
    move (many n H) (many n K) x y = ∑ i, move H K (pack x i) (pack y i) := by
  simp only [move,pack,many,← prod_mk_sum,sum_sub_distrib]

theorem reachable (H : A → ℝ) (K : B → ℝ) (ρ : Table (A × B)) (n : ℕ) (d : Vector) :
    d ∈ reaches H K ρ n ↔
    ∃ v : Fin n → Vector, (∀ i, v i ∈ moves H K ρ) ∧ ∑ i, v i = d := by
  constructor
  · rintro ⟨x,y,e,rfl⟩
    refine ⟨fun i => move H K (pack x i) (pack y i),?_,(move_sum H K x y).symm⟩
    exact fun i => ⟨pack x i,pack y i,(prod_ne_zero_iff.mp e) i (mem_univ _),rfl⟩
  rintro ⟨v,h,rfl⟩
  change ∀ i, ∃ x y, ρ x y ≠ 0 ∧ move H K x y = v i at h
  choose x y w z using h
  refine ⟨(boxes n).symm x,(boxes n).symm y,prod_ne_zero_iff.mpr (fun i _ => w i),?_⟩
  rw [move_sum]
  exact sum_congr rfl fun i _ => z i

end Collective

end ClockNetwork.Intervene.Visibility
