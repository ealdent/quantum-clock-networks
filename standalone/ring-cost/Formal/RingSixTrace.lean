import Formal.RingSixBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The trace pairing on two-by-two matrices. Three independent tests
leave a one-dimensional kernel, while four determine the matrix.
We use the bilinear pairing, with no complex conjugation of bra entries.
-/
noncomputable section
namespace RingSix
open Module

abbrev J := Fin 3
abbrev Triple (k : Type*) := J → M k

theorem casesJ (i : J) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

section Algebra
variable {k : Type*} [Field k]

def tr (A : M k) := A 0 0 + A 1 1
def pair (A B : M k) := tr (mm A B)
def tri (A B C : M k) := pair (mm A B) C
def cell (r s : D) : M k := fun i j => if i = r ∧ j = s then 1 else 0
def outer (x y : V k) : M k := fun i j => x i*y j
def adj (A : M k) : M k := ![![A 1 1,-A 0 1],![-A 1 0,A 0 0]]

theorem pair_eq (A B : M k) :
    pair A B = A 0 0*B 0 0+A 0 1*B 1 0+(A 1 0*B 0 1+A 1 1*B 1 1) := by
  simp only [pair,tr,mm_apply,dot,trn]

theorem pair_comm (A B : M k) : pair A B = pair B A := by rw [pair_eq,pair_eq]; ring
theorem pair_cell (A : M k) (r s) : pair A (cell r s) = A s r := by
  rcases casesD r with rfl|rfl <;> rcases casesD s with rfl|rfl <;> simp [pair_eq,cell]
theorem tri_pair (A B C : M k) : tri A B C = pair A (mm B C) := by
  rw [tri,pair,mm_assoc]; rfl
theorem cycle (A B C : M k) : tri A B C = tri B C A := by rw [tri_pair,pair_comm]; rfl
theorem tri_rank (u v : V k) (B C : M k) :
    tri (outer u v) B C = dot (act (trn B) v) (act C u) := by
  simp only [tri,pair_eq,mm,act,trn,dot,outer]; ring
theorem trace_square (A : M k) : tr A*tr A = tr (mm A A)+ (det A+det A) := by
  simp only [tr,det,wedge,mm,act,trn,dot]; ring
theorem insert (P B : M k) (i j) :
    mm (mm P B) P i j = pair P B*P i j - det P*adj B i j := by
  rcases casesD i with rfl|rfl <;> rcases casesD j with rfl|rfl <;>
    simp [pair_eq,det,wedge,mm,act,trn,dot,adj] <;> ring
theorem adj_right (A B : M k) (i j) :
    mm (mm A B) (adj B) i j = det B*A i j := by
  rcases casesD j with rfl|rfl <;> simp [det,wedge,mm,act,trn,dot,adj] <;> ring
theorem adj_left (A B : M k) (i j) :
    mm (adj A) (mm A B) i j = det A*B i j := by
  rcases casesD i with rfl|rfl <;> simp [det,wedge,mm,act,trn,dot,adj] <;> ring

theorem mm_sub_left (A B C : M k) : mm (A-B) C = mm A C - mm B C := by
  funext i j; simp only [mm_apply,dot,Pi.sub_apply]; ring
theorem mm_sub_right (A B C : M k) : mm A (B-C) = mm A B - mm A C := by
  funext i j; simp only [mm_apply,dot,trn,Pi.sub_apply]; ring
theorem mm_scale_left (a : k) (A B : M k) : mm (a • A) B = a • mm A B := by
  funext i j; simp only [mm_apply,dot,Pi.smul_apply,smul_eq_mul]; ring
theorem mm_scale_right (a : k) (A B : M k) : mm A (a • B) = a • mm A B := by
  funext i j; simp only [mm_apply,dot,trn,Pi.smul_apply,smul_eq_mul]; ring
theorem pair_sub (A B C : M k) : pair (A-B) C = pair A C - pair B C := by
  simp only [pair_eq,Pi.sub_apply]; ring
theorem pair_scale (a : k) (A B : M k) : pair (a • A) B = a*pair A B := by
  simp only [pair_eq,Pi.smul_apply,smul_eq_mul]; ring
theorem tri_sub (A B C D : M k) : tri (A-B) C D = tri A C D - tri B C D := by
  simp only [tri_pair,pair_sub]
theorem tri_scale (x : k) (A B C : M k) : tri (x • A) B C = x*tri A B C := by
  simp only [tri_pair,pair_scale]

theorem rank_one {A : M k} (d : det A = 0) (n : A ≠ 0) :
    ∃ u v : V k, A = outer u v := by
  have p : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact n (funext fun i => funext fun j => h i j)
  obtain ⟨i,j,h⟩ := p
  refine ⟨fun r => A r j,fun s => A i s / A i j,?_⟩
  funext r s
  rw [outer,← mul_div_assoc,eq_div_iff h]
  simp only [det,wedge] at d
  rcases casesD r with rfl|rfl <;> rcases casesD s with rfl|rfl <;>
    rcases casesD i with rfl|rfl <;> rcases casesD j with rfl|rfl <;>
      first | ring1 | linear_combination d | linear_combination -d

end Algebra

section Dimension
variable {I : Type*} [Fintype I]

def tests (A : I → M ℂ) : M ℂ →ₗ[ℂ] (I → ℂ) where
  toFun B i := pair (A i) B
  map_add' x y := by funext i; simp only [pair_eq,Pi.add_apply]; ring
  map_smul' c x := by
    funext i
    simp only [pair_eq,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem dual_coords [DecidableEq I] (f : (I → ℂ) →ₗ[ℂ] ℂ) (x : I → ℂ) :
    f x = ∑ i, f (Pi.single i 1)*x i := by
  classical
  have g : ∑ i, x i • (Pi.single i (1:ℂ) : I → ℂ) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i (1:ℂ) : I → ℂ)) := congrArg f g.symm
    _ = _ := by simp [map_sum,mul_comm]

theorem tests_onto {A : I → M ℂ} (p : LinearIndependent ℂ A) :
    LinearMap.range (tests A) = ⊤ := by
  classical
  by_contra n
  obtain ⟨f,ne,h⟩ := (LinearMap.range (tests A)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr n)
  have k (r s : D) : f (tests A (cell r s)) = 0 :=
    h (LinearMap.mem_range_self _ _)
  have z : ∑ i, f (Pi.single i 1) • A i = 0 := by
    funext i j
    have e := k j i
    rw [dual_coords] at e
    simpa only [tests,LinearMap.coe_mk,AddHom.coe_mk,pair_cell,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using e
  have b := Fintype.linearIndependent_iff.mp p _ z
  apply ne
  apply LinearMap.ext
  intro x
  rw [dual_coords]
  simp [b]

theorem table_dim : finrank ℂ (M ℂ) = 4 := by
  rw [finrank_pi_fintype]
  simp [V,D]

theorem test_count {A : I → M ℂ} (p : LinearIndependent ℂ A) :
    Fintype.card I + finrank ℂ (LinearMap.ker (tests A)) = 4 := by
  have e := LinearMap.finrank_range_add_finrank_ker (tests A)
  rwa [tests_onto p,finrank_top,finrank_pi,table_dim] at e

theorem common_line {A : Triple ℂ} (p : LinearIndependent ℂ A) {X Y : M ℂ}
    (x : ∀ i, pair X (A i) = 0) (y : ∀ i, pair Y (A i) = 0) (n : X ≠ 0) :
    ∃ c : ℂ, c • X = Y := by
  have d : finrank ℂ (LinearMap.ker (tests A)) = 1 := by
    have q := test_count p
    rw [Fintype.card_fin] at q
    omega
  have m (Z) (h : ∀ i, pair Z (A i) = 0) : Z ∈ LinearMap.ker (tests A) :=
    LinearMap.mem_ker.mpr (funext fun i => (pair_comm _ _).trans (h i))
  have v : (⟨X,m X x⟩ : LinearMap.ker (tests A)) ≠ 0 :=
    fun e => n (congrArg Subtype.val e)
  obtain ⟨c,h⟩ := exists_smul_eq_of_finrank_eq_one d v ⟨Y,m Y y⟩
  exact ⟨c,congrArg Subtype.val h⟩

theorem four_tests {A : H → M ℂ} (p : LinearIndependent ℂ A) {X : M ℂ}
    (x : ∀ i, pair X (A i) = 0) : X = 0 := by
  have d : finrank ℂ (LinearMap.ker (tests A)) = 0 := by
    have q := test_count p
    rw [show Fintype.card H = 4 by decide] at q
    omega
  have n := Submodule.finrank_eq_zero.mp d
  have h : X ∈ LinearMap.ker (tests A) :=
    LinearMap.mem_ker.mpr (funext fun i => (pair_comm _ _).trans (x i))
  rw [n] at h
  exact h

end Dimension
end RingSix
