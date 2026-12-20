import Formal.ClockLagProfileScale

/-!
Positive certificates are finite lists of integer monomials. Evaluate at integer radii and ratios, then rescale once to obtain a physical separating test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagProfile
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LagShape (Domain Level Test Least Rate)
open LotList (row moment)
open scoped Real
variable {a e m n k N D : ℕ} {δ t p u : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

abbrev Table := List (ℕ × ℕ × ℤ)

def integer (i : Fin 4) (j : Fin m) : Table → ℤ
  | [] => 0
  | (a,e,c)::xs => c * (radius i:ℤ)^a * (2^j.val)^e + integer i j xs

def poly : Table → ℝ → ℝ → ℝ
  | [] => fun _ _ => 0
  | (a,e,c)::xs => fun p u => LagMoment.term ((c:ℝ) * 100^a * 64^e) a e p u + poly xs p u

def Allowed (xs : Table) (D k : ℕ) :=
  ∀ x ∈ xs, x.1 ≤ x.2.1 ∧ x.2.1 ≤ 2*x.1 ∧ x.1 ≤ D ∧ x.2.1 ≤ k

def Correct (xs : Table) (m : ℕ) :=
  ∀ j : Fin m, 0 < integer 0 j xs ∧ integer 1 j xs < 0 ∧
    0 < integer 2 j xs ∧ integer 3 j xs < 0

theorem level {xs : Table} (h : Allowed xs D k) : Level (2*D+3) k (poly xs) := by
  induction xs with
  | nil => exact LagShape.zero (by omega) _
  | cons x xs ih =>
    obtain ⟨a,e,c⟩ := x
    obtain ⟨l,q,r,y⟩ := h _ List.mem_cons_self
    change a ≤ D at r
    exact .add (.one _ l q (by omega) y) (ih fun z g => h z (List.mem_cons_of_mem _ g))

theorem evaluate (i : Fin 4) (j : Fin m) (xs : Table) :
    poly xs (population i) (ratio j) = (integer i j xs : ℝ) := by
  induction xs with
  | nil => simp [poly,integer]
  | cons x xs ih =>
    obtain ⟨a,e,c⟩ := x
    simp only [poly,integer,LagMoment.term,SevenSteps.rate]
    rw [ih,ratio]
    push_cast
    rw [div_pow,mul_pow,one_div,inv_pow]
    field_simp

theorem all : family = Set.range population := by
  ext p
  constructor
  · intro h
    simp only [family,PortCut.candidates,Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,
      or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  rintro ⟨i,rfl⟩
  exact (listed i).1

theorem certify {xs : Table} (b : Allowed xs D k) (r : Correct xs m) :
    Test family (ratios m) (2*D+3) k := by
  refine ⟨_,level b,?_⟩
  rw [all]
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rw [evaluate]
  obtain ⟨a,l,c,d⟩ := r j
  have a' : 0 < (integer 0 j xs:ℝ) := by exact_mod_cast a
  have l' : (integer 1 j xs:ℝ) < 0 := by exact_mod_cast l
  have c' : 0 < (integer 2 j xs:ℝ) := by exact_mod_cast c
  have d' : (integer 3 j xs:ℝ) < 0 := by exact_mod_cast d
  fin_cases i
  · exact mul_pos (by norm_num [skew,PortPoly.overlap,SevenSteps.population]) a'
  · exact mul_pos_of_neg_of_neg (by norm_num [skew,PortPoly.overlap,SevenSteps.population]) l'
  · exact mul_pos (by norm_num [skew,PortPoly.overlap,SevenSteps.population]) c'
  · exact mul_pos_of_neg_of_neg (by norm_num [skew,PortPoly.overlap,SevenSteps.population]) d'

end ClockNetwork.LagProfile
