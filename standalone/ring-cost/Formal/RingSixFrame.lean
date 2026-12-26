import Formal.RingSixPower
import Formal.RingSixPull

/-!
A family of local linear tests may use unbounded coefficients on the
input. Completeness survives the limit whenever the *output columns*
are bounded. In particular one small block may be magnified.
-/
noncomputable section
namespace RingSix
open RingGram RingProduct Matrix
open scoped ComplexConjugate

abbrev ArrayAt (E I k : Type) := E → I → I → k

variable {E I L : Type} [Fintype E] [DecidableEq E] [Fintype I] [Fintype L]

def read {k : Type} [CommSemiring k] (a b : I → k) := ∑ j, a j*b j
def outputs {k : Type} [CommSemiring k] (G : ArrayAt E I k) (z : Local E I k) : Local E I k :=
  fun i j => read (G i j) (z i)
def evals {k : Type} [CommSemiring k] (x r : Local E I k) : k :=
  ∏ i, read (r i) (x i)

omit [DecidableEq E] [Fintype L] in
theorem seq_evals (x t : ℕ → Local E I ℂ) :
    seq (fun n => evals (x n) (t n)) = evals (fun i j => seq (fun n => x n i j))
      (fun i j => seq (fun n => t n i j)) := by
  simp only [evals,read,seq_prod,seq_sum,seq_mul]

omit [DecidableEq E] in
theorem power_vec (A : Matrix L I ℂ) (x : I → ℂ) :
    (↑(RingTensor.sq (A *ᵥ x)) : ℂ) = star x ⬝ᵥ gram A *ᵥ x := by
  rw [gram,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]
  simp only [RingTensor.sq,dotProduct,Pi.star_apply,Complex.star_def,Complex.ofReal_sum,star_square]

omit [DecidableEq E] in
theorem same_power {J : Type} [Fintype J] {U : Matrix L I ℂ} {V : Matrix J I ℂ}
    (p : gram U = gram V) (x : I → ℂ) : RingTensor.sq (U *ᵥ x) = RingTensor.sq (V *ᵥ x) :=
  Complex.ofReal_injective (by rw [power_vec,power_vec,p])

theorem joint_vec (G : E → Mat I) (z : Local E I ℂ) :
    joint G *ᵥ bundle z = bundle (outputs (fun i => G i) z) := by
  funext x
  simp only [joint,of_apply,bundle,mulVec,dotProduct,← Finset.prod_mul_distrib,outputs,read]
  exact (Fintype.prod_sum (fun i j => G i (x i) j * z i j)).symm

omit [Fintype L] in
theorem family_vec (t : L → Local E I ℂ) (x : Local E I ℂ) :
    family t *ᵥ bundle x = fun l => evals x (t l) := by
  funext l
  simp only [family,of_apply,bundle,mulVec,dotProduct,← Finset.prod_mul_distrib,evals,read]
  exact (Fintype.prod_sum (fun i j => t l i j * x i j)).symm

omit [Fintype L] in
theorem power_bundle (x : Local E I ℂ) :
    RingTensor.sq (bundle x) = ∏ i, RingTensor.sq (x i) := by
  simp only [bundle,RingTensor.sq,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun i j => ‖x i j‖^2)).symm

theorem measured (G : E → Mat I) (t : L → Local E I ℂ) (p :
    gram (family t * joint G) = gram (joint G)) (z : Local E I ℂ) :
    RingTensor.sq (fun l => evals (outputs (fun i => G i) z) (t l)) =
      ∏ i, RingTensor.sq (outputs (fun i => G i) z i) := by
  have h := same_power p (bundle z)
  rwa [← mulVec_mulVec,joint_vec,family_vec,power_bundle] at h

def array (G : ℕ → E → Mat I) : ArrayAt E I K := fun i j k => seq (fun n => G n i j k)
def limitRows (t : ℕ → L → Local E I ℂ) : L → Local E I K :=
  fun l i j => seq (fun n => t n l i j)

structure Frame (G : ArrayAt E I K) (t : L → Local E I K) : Prop where
  bounded : ∀ l i j, Bdd (t l i j)
  test : ∀ z, mass (fun l => evals (outputs G z) (t l)) = ∏ i, mass (outputs G z i)

theorem measured_limit (G : ℕ → E → Mat I) (t : ℕ → L → Local E I ℂ)
    (b : ∀ n l i j, ‖t n l i j‖ ≤ 1) (p : ∀ n,
    gram (family (t n) * joint (G n)) = gram (joint (G n))) : Frame (array G) (limitRows t) := by
  refine ⟨fun l i j => Bdd.of_bound (f := fun n => t n l i j) (Filter.Eventually.of_forall
    (fun n => b n l i j)),fun z => ?_⟩
  choose f h using fun i j => seq_onto (z i j)
  have w := seq_eq (fun n => congrArg Complex.ofReal (measured _ _ (p n) (fun i j => f i j n)))
  simp only [Complex.ofReal_prod,seq_prod,seq_mass,seq_evals,outputs,read,seq_sum,seq_mul,h] at w
  exact w

variable {G : ArrayAt E I K} {t : L → Local E I K} {x : Local E I K}

def supportedAt (A : I → I → K) (y : I → K) :=
  (∀ j, Bdd (y j)) ∧ ∃ z, ∀ j, y j = read (A j) z

def supportedBy (G : ArrayAt E I K) (x : Local E I K) :=
  ∀ i, supportedAt (G i) (x i)

def scoreAt (x : I → K) := RingTensor.sq fun j => sh (x j)

omit [DecidableEq E] in
theorem Frame.limit (h : Frame G t) (s : supportedBy G x) :
    RingTensor.sq (fun l => sh (evals x (t l))) = ∏ i, scoreAt (x i) := by
  choose z p using fun i => (s i).2
  have eq : outputs G z = x := funext fun i => funext fun j => (p i j).symm
  have b (l) : Bdd (evals x (t l)) := (sh_prod (f := fun i => read (t l i) (x i))
    (fun i _ => Bdd.sum (fun j _ => (h.bounded _ _ _).mul ((s i).1 j)))).1
  apply Complex.ofReal_injective
  rw [← sh_mass b,← eq,h.test,eq,(sh_prod (f := fun i => mass (x i))
    (fun i _ => bdd_mass (s i).1)).2,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => sh_mass (s i).1

theorem scoreAt_live {x z : I → K} (h : ∀ i, Bdd (x i)) (b : ∀ i, Bdd (z i))
    (p : sh (read z x) ≠ 0) : scoreAt x ≠ 0 := by
  apply mass_ne
  by_contra! n
  apply p
  rw [read,sh_sum (f := fun i => z i*x i) (fun i _ => (b i).mul (h i))]
  exact Finset.sum_eq_zero fun i _ => by rw [sh_mul (b i) (h i),n,mul_zero]

end RingSix
