import SplitWickLimitColumn

/-! # The two-mode degree-ten test for the vacuum column

Only the classical restriction to two creation variables enters here.
The scalar coefficient 1/5184 includes the normalized trace polarization.
-/
noncomputable section
namespace ADM.SplitWick.Wave.Trace
open Grid MvPolynomial
set_option maxHeartbeats 700000
variable {σ : Type}

def occupation (a b : σ) : σ →₀ ℕ := Finsupp.single a 8 + Finsupp.single b 2

theorem support [DecidableEq σ] (a b : σ) : (occupation a b).support = {a,b} := by
  ext i
  by_cases h : i = a <;> by_cases g : i = b <;>
    simp [occupation,Finsupp.single_apply,h,g]

theorem occupation_weight {a b : σ} (h : a ≠ b) :
    weight (occupation a b) = 80640 := by
  classical
  rw [weight,Finsupp.prod,support,Finset.prod_insert (by simp [h]),Finset.prod_singleton]
  norm_num [occupation,Finsupp.single_apply,h,h.symm,Nat.factorial]

theorem occupation_injective (a : σ) : Function.Injective (occupation a) := by
  intro b c h
  exact (Finsupp.single_left_inj (by decide : (2:ℕ) ≠ 0)).mp (add_left_cancel h)

theorem occupation_left (a b : σ) :
    (occupation a b).sumElim (0 : σ →₀ ℕ) = occupation (Sum.inl a) (Sum.inl b) := by
  classical
  ext i
  cases i <;> simp [occupation,Finsupp.single_apply]

variable [DecidableEq σ]

/-- Projection to a selected set of creation variables. -/
def keep (S : Finset σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun i => if i ∈ S then X i else 0

theorem coeff_keep (S : Finset σ) (n : σ →₀ ℕ) (hn : n.support ⊆ S) (P : MvPolynomial σ ℂ) :
    coeff n (keep S P) = coeff n P := by
  induction P using MvPolynomial.induction_on generalizing n with
  | C c => rw [algHom_C,MvPolynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add,coeff_add,coeff_add,hf n hn,hg n hn]
  | mul_X f i ih =>
    have hsub : (n - Finsupp.single i 1).support ⊆ S := by
      intro j hj
      refine hn (Finsupp.mem_support_iff.mpr fun h => Finsupp.mem_support_iff.mp hj ?_)
      simp [h]
    rw [map_mul]
    have he : keep S (X i) = if i ∈ S then X i else 0 := by rw [keep,aeval_X]
    rw [he,coeff_mul_X' n i f]
    split
    · rw [coeff_mul_X',ih _ hsub]
    · rename_i hi
      rw [mul_zero,coeff_zero,if_neg (fun h => hi (hn h))]

/-- Coefficients of (3/2) mean[((y + z w)/√6)^10].
The moment of order j is the mean of w^j. -/
def kinetic (a b : σ) (M : ℕ → ℂ) : MvPolynomial σ ℂ :=
  ∑ j ∈ Finset.range 11, ((Nat.choose 10 j : ℂ) * M j / 5184) •
    (X a ^ (10-j) * X b ^ j)

theorem kinetic_coeff {a b : σ} (h : a ≠ b) (M : ℕ → ℂ) (hm : M 2 = 1) :
    coeff (occupation a b) (kinetic a b M) = 5/576 := by
  rw [kinetic,coeff_sum,Finset.sum_eq_single_of_mem 2 (by decide)]
  · norm_num [coeff_smul,X_pow_eq_monomial,monomial_mul,coeff_monomial,occupation,
      Nat.choose,hm]
  intro j _ hj
  have he : Finsupp.single a (10-j) + Finsupp.single b j ≠ occupation a b := by
    intro eq
    have hy := DFunLike.congr_fun eq b
    simp [occupation,h.symm] at hy
    exact hj hy
  rw [coeff_smul,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,coeff_monomial,
    if_neg he,smul_zero]

def Restriction (a b : σ) (P : MvPolynomial σ ℂ) : Prop :=
  ∃ (M : ℕ → ℂ) (R : MvPolynomial σ ℂ), M 2 = 1 ∧ R.totalDegree ≤ 8 ∧
    keep {a,b} P = kinetic a b M + R

theorem Restriction.coefficient {a b : σ} (ha : a ≠ b) {P : MvPolynomial σ ℂ}
    (h : Restriction a b P) : coeff (occupation a b) P = 5/576 := by
  obtain ⟨M,R,hm,hr,hp⟩ := h
  have hw : (∑ i ∈ (occupation a b).support, occupation a b i) = 10 := by
    rw [support,Finset.sum_insert (by simp [ha]),Finset.sum_singleton]
    simp [occupation,ha,ha.symm]
  rw [←coeff_keep {a,b} (occupation a b) (by rw [support]) P,hp,coeff_add,
    kinetic_coeff ha M hm,coeff_eq_zero_of_totalDegree_lt (f:=R) (by rw [hw]; omega),add_zero]

#print axioms support
#print axioms occupation_weight
#print axioms occupation_injective
#print axioms occupation_left
#print axioms coeff_keep
#print axioms kinetic_coeff
#print axioms Restriction.coefficient
end ADM.SplitWick.Wave.Trace

namespace ADM.SplitWick.Wave.Trace
open Grid MvPolynomial
variable {β κ : Type} [DecidableEq β] [DecidableEq κ]
  {s : ℝ} {f : ClassicalData β κ} {B : Form β κ}

/-- Only two real external waves are needed for each test. The restriction
is an equality after retaining just the two creation variables. -/
def TwoWaves (s : ℝ) (f : ClassicalData β κ) (x y : β) (i : κ) : Prop :=
  let T : Finset β := {x,y}
  ∃ P : MvPolynomial (Label (↥T) κ) ℂ, (∀ q, realValue q P = f T q) ∧
    Restriction (Sum.inl (x,i)) (Sum.inl (y,i)) (substitute s T P)

theorem matrix (hB : Encodes s f B) (x y : β) (i : κ) (hxy : x ≠ y)
    (h : TwoWaves s f x y i) :
    B (basis (occupation (x,i) (y,i))) 1 =
      (Real.sqrt 80640 : ℂ) * (5/576) := by
  let T : Finset β := {x,y}
  obtain ⟨P,hP,hR⟩ := h
  obtain ⟨Q,hQ,hmat⟩ := hB T
  have he : Q = P := real_ext (fun q => (hQ q).trans (hP q).symm)
  have hn : Covers T (occupation (x,i) (y,i)) := by
    intro k hk j
    simp only [T,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [occupation,hk.1,hk.2]
  have hm : Covers T (0 : (β × κ) →₀ ℕ) := fun _ _ _ => rfl
  have hne : (x,i) ≠ (y,i) := fun he => hxy (congrArg Prod.fst he)
  rw [←basis_vacuum,hmat _ _ hn hm,he,vacuum_extract,occupation_left,
    Restriction.coefficient (Sum.inl_injective.ne hne) hR,occupation_weight hne]

/-- A repeated two-mode trace test excludes a Hilbert representative of the
vacuum column, even though all the individual matrix elements are finite. -/
theorem unbounded (hB : Encodes s f B) (x : β) (k : ℕ → β) (i : κ)
    (hi : Function.Injective k) (hx : ∀ j, x ≠ k j) (h : ∀ j, TwoWaves s f x (k j) i) :
    ¬BoundedColumn B 1 := by
  have hocc : Function.Injective (fun j => occupation (x,i) (k j,i)) := by
    intro r u he
    exact hi (congrArg Prod.fst (occupation_injective (x,i) he))
  have hpos : (Real.sqrt 80640 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact unbounded_column B 1 _ hocc _
    (mul_ne_zero hpos (by norm_num : (5:ℂ)/576 ≠ 0))
    (fun j => matrix hB x (k j) i (hx j) (h j))

#print axioms matrix
#print axioms unbounded
end ADM.SplitWick.Wave.Trace
