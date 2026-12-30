import HalfFockExpectation

/-! # A positive definite form and symmetric spatial generators
The infinitesimal half-density transport is skew for the covariance,
so its product derivation times i is symmetric on all cylinders.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped ComplexConjugate
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 210000

theorem expect_D (X : Vec R) (p : P) : expect (D X p) = 0 := by
  induction p using wick_induction with
  | constant z => rw [D_lit,map_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,zero_add]
  | scale c p ih => rw [map_smul,map_smul,ih,smul_zero]
  | step f p ih =>
    rw [D_mul,D_field,smul_mul_assoc,map_add,map_smul,stein,stein,d_D,map_sub,map_smul,ih]
    abel

def form : P →ₛₗ[starRingEnd ℂ] P →ₗ[ℂ] ℂ where
  toFun p := {
    toFun q := expect (adj p * q)
    map_add' q r := by rw [mul_add,map_add]
    map_smul' z q := by rw [mul_smul_comm,map_smul]; rfl }
  map_add' p q := by
    apply LinearMap.ext
    intro r
    change expect (adj (p+q) * r) = expect (adj p * r) + expect (adj q * r)
    rw [map_add,add_mul,map_add]
  map_smul' z p := by
    apply LinearMap.ext
    intro r
    change expect (adj (z • p) * r) = conj z • expect (adj p * r)
    rw [map_smulₛₗ,smul_mul_assoc,map_smul]

theorem form_apply (p q : P) : form p q = expect (adj p * q) := rfl

theorem form_conj (p q : P) : conj (form q p) = form p q := by
  rw [form_apply,form_apply,← expect_adj,adj_mul,adj_adj,mul_comm]

theorem square_val (p : P) (h : R) : (adj p * p).val h = ((‖p.val h‖^2 : ℝ) : ℂ) := by
  change conj (p.val h) * p.val h = _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem form_nonneg (p : P) : 0 ≤ (form p p).re := by
  apply expect_nonneg
  intro x
  rw [square_val,Complex.ofReal_re]
  exact sq_nonneg _

theorem form_pos {p : P} (hp : p ≠ 0) : 0 < (form p p).re := by
  obtain ⟨x,hx⟩ : ∃ x, p.val x ≠ 0 := by
    by_contra! h
    exact hp (ext h)
  apply expect_pos _ _ x
  · rw [square_val,Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  · intro y
    rw [square_val,Complex.ofReal_re]
    exact sq_nonneg _

theorem form_definite {p : P} : form p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    have g := form_pos hp
    rw [h,Complex.zero_re] at g
    exact (lt_irrefl _ g)
  · rintro rfl
    exact map_zero _

theorem form_one : form 1 1 = 1 := by
  rw [form_apply,mul_one,expect_adj,expect_one,map_one]

theorem form_field (f : R) (p q : P) : form (field f * p) q = form p (field f * q) := by
  rw [form_apply,form_apply,adj_mul,adj_field,mul_comm (field f),mul_assoc]

theorem form_real (r : P) (hr : adj r = r) (p q : P) : form (r*p) q = form p (r*q) := by
  rw [form_apply,form_apply,adj_mul,hr,mul_comm r,mul_assoc]

theorem form_D (X : Vec R) (p q : P) : form (D X p) q = form p (D X q) := by
  have h := expect_D X (adj p * q)
  rw [D_mul,map_add] at h
  have e : -(D X (adj p)) * q = -(D X (adj p) * q) := by ring
  rw [form_apply,form_apply,adj_D,e,expect.map_neg]
  linear_combination -h

#print axioms expect_D
#print axioms form_conj
#print axioms form_definite
#print axioms form_one
#print axioms form_field
#print axioms form_real
#print axioms form_D
end ADM.Quantum.HalfFock
