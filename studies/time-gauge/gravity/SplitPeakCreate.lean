import SplitPeakBase

/-! # Exact degree and creation polynomial of the single-site kinetic term -/
noncomputable section
namespace ADM.Split.Peak
open SplitLimit SplitWick SplitADM TorusSpace MvPolynomial
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

abbrev LocalPoly := MvPolynomial Slot ℂ

def letter (b : Bool) (i : Slot) : LocalPoly := (if b then Complex.I else (1:ℂ)) • X i

def matrix (b : Bool) : Tensor LocalPoly :=
  fun i j => half LocalPoly * (letter b (i,j) + letter b (j,i))

/-- A single nine-variable polynomial, independent of the lattice site and cutoff. -/
def created : LocalPoly := kineticNum (matrix false) (matrix true)

theorem half_poly : half LocalPoly = C (1/2:ℂ) := by
  rw [half,IsScalarTower.algebraMap_eq ℝ ℂ LocalPoly,RingHom.comp_apply]
  simp [algebraMap_eq]

private def Creates (e : E) (d : ℕ) (P : LocalPoly) : Prop :=
  ∀ (n : ℕ) (s : Site n), Fits s (fun l => l.length = d) e ∧
    (expand n e s).wick (F n) 1 = rename (Prod.mk s) P

namespace Creates
variable {e g : E} {d r : ℕ} {P Q : LocalPoly}

private theorem add (h : Creates e d P) (k : Creates g d Q) :
    Creates (.add e g) d (P+Q) := by
  intro n s
  refine ⟨(h n s).1.add (k n s).1,?_⟩
  rw [expand,Block.wick_plus,LinearMap.add_apply,(h n s).2,(k n s).2,map_add]

private theorem sub (h : Creates e d P) (k : Creates g d Q) :
    Creates (.sub e g) d (P-Q) := by
  intro n s
  refine ⟨(h n s).1.sub (k n s).1,?_⟩
  rw [expand,Block.wick_plus,Block.wick_scale,LinearMap.add_apply,LinearMap.smul_apply,
    (h n s).2,(k n s).2,map_sub,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,sub_eq_add_neg]

private theorem mul (h : Creates e d P) (k : Creates g r Q) :
    Creates (.mul e g) (d+r) (P*Q) := by
  intro n s
  refine ⟨(h n s).1.mul (k n s).1 (fun l m hl hm => ?_),?_⟩
  · exact (List.length_append).trans (congrArg₂ (· + ·) hl hm)
  rw [expand,prod_vacuum,(h n s).2,(k n s).2,map_mul]

private theorem zero (d : ℕ) : Creates (.coeff 0) d 0 := by
  intro n s
  refine ⟨Fits.zero s _,?_⟩
  rw [expand,Block.wick_atom,show sample n 0 s = 0 from map_zero (TorusSpace.eval _)]
  simp

private theorem half_coeff : Creates (.coeff (half R)) 0 (half LocalPoly) := by
  intro n s
  refine ⟨Block.on_atom _ rfl,?_⟩
  rw [expand,Block.wick_atom,LinearMap.smul_apply,Family.W_nil,Module.End.one_apply,
    half_poly,rename_C,smul_eq_C_mul,mul_one]
  have he : sample n (half R) s = (1/2:ℝ) := (TorusSpace.eval _).commutes _
  rw [he]
  push_cast
  rfl

private theorem field (b : Bool) (i : Slot) :
    Creates (.field (i,b)) 1 (letter b i) := by
  intro n s
  refine ⟨Fits.field rfl,?_⟩
  rw [expand,Block.wick_atom,LinearMap.smul_apply,F,Grid.vacuum]
  cases b <;> simp [letter,Grid.raiseCoeff,Grid.mode]

private theorem total {A : I → E} {p : I → LocalPoly} (h : ∀ i, Creates (A i) d (p i)) :
    Creates (Expr.total A) d (∑ i, p i) := by
  have aux (l : List I) :
      Creates (l.foldr (fun i a => Expr.add (A i) a) (.coeff 0)) d (l.map p).sum := by
    induction l with
    | nil => exact zero d
    | cons i l ih => exact (h i).add ih
  rw [Expr.total,←Finset.sum_map_toList]
  exact aux _

private theorem pos (i j : I) : Creates (q i j) 1 (matrix false i j) :=
  half_coeff.mul ((field _ _).add (field _ _))

private theorem mom (i j : I) : Creates (p i j) 1 (matrix true i j) :=
  half_coeff.mul ((field _ _).add (field _ _))

private theorem determinant : Creates deltaE 3 (det (matrix false)) := by
  have h (a b c d : I) := ((pos a c).mul (pos b d)).sub ((pos a d).mul (pos b c))
  exact (((pos 0 0).mul (h 1 2 1 2)).sub ((pos 0 1).mul (h 1 2 0 2))).add
    ((pos 0 2).mul (h 1 2 0 1))

private theorem lower (i j : I) :
    Creates (loweredE i j) 3 (both (matrix false) (matrix true) i j) :=
  total fun k => (pos i k).mul (total fun l => (pos j l).mul (mom k l))

private theorem contract {a b : Tensor E} {x y : Tensor LocalPoly}
    (h : ∀ i j, Creates (a i j) d (x i j)) (k : ∀ i j, Creates (b i j) r (y i j)) :
    Creates (pairE a b) (d+r) (pair x y) :=
  total fun i => total fun j => (h i j).mul (k i j)

private theorem kinetic_poly : Creates kinetic 10 created := by
  rw [created,kineticNum,pow_two,pow_two]
  exact (determinant.mul determinant).mul
    ((contract mom lower).sub (half_coeff.mul ((contract pos mom).mul (contract pos mom))))

private theorem support (h : Creates e d P) (n : ℕ) (s : Site n) (hF : Fits s (central s) e) :
    (expand n e s).On (fun l => l.length = d ∧ ∀ a ∈ l, a.1 = s) :=
  fun i hi hc => ⟨(h n s).1 i hi hc,hF i hi hc⟩

private theorem vacuum (h : Creates e d P) (n : ℕ) (s : Site n) :
    (expand n e s).wick (F n) 1 = rename (Prod.mk s) P := (h n s).2

end Creates

attribute [local irreducible] kinetic

theorem kinetic_support (n : ℕ) (s : Site n) :
    (expand n kinetic s).On (fun l => l.length = 10 ∧ ∀ a ∈ l, a.1 = s) :=
  Creates.kinetic_poly.support n s (fit_kinetic s)

theorem kinetic_vacuum (n : ℕ) (s : Site n) :
    (expand n kinetic s).wick (F n) 1 = rename (Prod.mk s) created :=
  Creates.kinetic_poly.vacuum n s

#print axioms half_poly
#print axioms kinetic_support
#print axioms kinetic_vacuum
end ADM.Split.Peak
