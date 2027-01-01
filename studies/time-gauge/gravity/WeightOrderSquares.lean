import WeightDomain

/-! # Positivity and null vectors on the restricted complex polynomial space

The real nonnegative ray in the complex plane distinguishes positivity on
algebraic squares from positivity on all pointwise nonnegative functions.
-/
noncomputable section
namespace ADM.Quantum.Weight
open Wheeler HJ
open scoped ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {G : L → Prop}

namespace OrderTest

def unit (G : L → Prop) : domain G := ⟨seed,seed_mem G⟩

def label {a : L} (ha : G a) : domain G := ⟨atom a,atom_mem ha⟩

def times (p q : domain G) : domain G :=
  ⟨waveMul p.val q.val,waveMul_mem p.property q.property⟩

def adj (p : domain G) : domain G := ⟨waveConj p.val,waveConj_mem p.property⟩

def square (p : domain G) : domain G := times (adj p) p

theorem ext {p q : domain G} (e : ∀ z, p.val.val z = q.val.val z) : p = q :=
  Subtype.ext (Subtype.ext (funext e))

theorem unit_val (G : L → Prop) (z : Q) : (unit G).val.val z = 1 := seed_apply z

theorem label_val {a : L} (ha : G a) (z : Q) :
    (label ha).val.val z = (region.calculus.value z a : ℂ) := atom_apply a z

theorem times_val (p q : domain G) (z : Q) :
    (times p q).val.val z = p.val.val z * q.val.val z := rfl

theorem adj_val (p : domain G) (z : Q) :
    (adj p).val.val z = conj (p.val.val z) := rfl

theorem adj_label {a : L} (ha : G a) : adj (label ha) = label ha := by
  apply ext
  intro z
  rw [adj_val,label_val,Complex.conj_ofReal]

theorem unit_left (p : domain G) : times (adj (unit G)) p = p := by
  apply ext
  intro z
  rw [times_val,adj_val,unit_val,map_one,one_mul]

theorem square_val (p : domain G) (z : Q) :
    (square p).val.val z = ((‖p.val.val z‖^2 : ℝ) : ℂ) := by
  rw [square,times_val,adj_val,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def Nonneg (c : ℂ) : Prop := ∃ r : ℝ, 0 ≤ r ∧ c = (r:ℂ)

def Pointwise (p : domain G) : Prop := ∀ z, Nonneg (p.val.val z)

theorem square_nonneg (p : domain G) : Pointwise (square p) :=
  fun z => ⟨_,sq_nonneg _,square_val p z⟩

private theorem affine_zero (a b : ℂ) (h : ∀ t : ℝ, Nonneg (a + (t:ℂ)*b)) : b = 0 := by
  obtain ⟨x,_,hx⟩ := h 0
  obtain ⟨y,_,hy⟩ := h 1
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hx
  simp only [Complex.ofReal_one,one_mul,hx] at hy
  have e : b = ((y-x:ℝ):ℂ) := by
    rw [Complex.ofReal_sub,← hy]
    ring
  by_cases he : y-x = 0
  · rw [e,he,Complex.ofReal_zero]
  obtain ⟨r,hr,er⟩ := h (-(x+1)/(y-x))
  rw [hx,e,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_inj,
    div_mul_cancel₀ _ he] at er
  linarith

private theorem shifted_square (p q : domain G) (t : ℝ) :
    square (q + (t:ℂ) • p) = square q +
      (t:ℂ) • (times (adj p) q + times (adj q) p) + ((t:ℂ)^2) • square p := by
  apply ext
  intro z
  simp only [square,times_val,adj_val,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,Complex.conj_ofReal]
  ring

end OrderTest
open OrderTest

def SquarePositive (ℓ : ↥(domain G) →ₗ[ℂ] ℂ) : Prop := ∀ p, Nonneg (ℓ (square p))

def OrderPositive (ℓ : ↥(domain G) →ₗ[ℂ] ℂ) : Prop :=
  ∀ p : domain G, Pointwise p → Nonneg (ℓ p)

variable {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}

theorem OrderPositive.squares (h : OrderPositive ℓ) : SquarePositive ℓ :=
  fun p => h _ (square_nonneg p)

theorem evalAt_squares {r : L → ℝ} (h : Consistent G r) : SquarePositive (evalAt h) :=
  fun p => ⟨_,sq_nonneg _,evalAt_square h p.property⟩

private theorem cross_zero (h : SquarePositive ℓ) {p : domain G}
    (hp : ℓ (square p) = 0) (q : domain G) :
    ℓ (times (adj p) q) + ℓ (times (adj q) p) = 0 := by
  refine affine_zero (ℓ (square q)) _ fun t => ?_
  have he := h (q + (t:ℂ) • p)
  rwa [shifted_square,map_add,map_add,map_smul,map_smul,map_add,hp,smul_zero,add_zero,
    smul_eq_mul] at he

/-- A null vector pairs to zero against all tests. Use the real affine
line in each of the directions q and i q, without an inner-product assumption. -/
theorem SquarePositive.radical (h : SquarePositive ℓ) {p : domain G}
    (hp : ℓ (square p) = 0) (q : domain G) : ℓ (times (adj p) q) = 0 := by
  have a := cross_zero h hp q
  have b := cross_zero h hp (Complex.I • q)
  have e : times (adj p) (Complex.I • q) = Complex.I • times (adj p) q := by
    apply OrderTest.ext
    intro z
    simp only [times_val,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    ring
  have f : times (adj (Complex.I • q)) p = (-Complex.I) • times (adj q) p := by
    apply OrderTest.ext
    intro z
    simp only [times_val,adj_val,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      map_mul,Complex.conj_I]
    ring
  rw [e,f,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,← sub_eq_add_neg,← mul_sub] at b
  have u := (mul_eq_zero.mp b).resolve_left Complex.I_ne_zero
  linear_combination a / 2 + u / 2

theorem SquarePositive.unit_zero (h : SquarePositive ℓ) (he : ℓ (unit G) = 0) : ℓ = 0 := by
  have hu : ℓ (square (unit G)) = 0 := by rw [square,unit_left,he]
  apply LinearMap.ext
  intro p
  simpa only [unit_left] using h.radical hu p

#print axioms OrderTest.square_nonneg
#print axioms OrderPositive.squares
#print axioms evalAt_squares
#print axioms SquarePositive.radical
#print axioms SquarePositive.unit_zero
end ADM.Quantum.Weight
