import TorusGravitonOpRaise

/-! # Two polynomial weights controlled by a common spectator expectation -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (law analyze diagonal diagonal_integrable)
open Fluct (rise rise_nonneg)
variable {i : Site} {C : Probe AllMode}

/-- A spectator probe commutes with both factors of the pair operator. -/
theorem E_commutes
    (hl : ∀ z w, C.value (Function.update z (left i) w) = C.value z)
    (hr : ∀ z w, C.value (Function.update z (right i) w) = C.value z)
    (n m : ℕ) : C.op * E i n m = E i n m * C.op := by
  rw [E,← mul_assoc,Fluct.E_commutes hl,mul_assoc,Fluct.E_commutes hr,← mul_assoc]

theorem block_expect_le (hc : ∀ z, 0 ≤ C.value z)
    (hl : ∀ z w, C.value (Function.update z (left i) w) = C.value z)
    (hr : ∀ z w, C.value (Function.update z (right i) w) = C.value z)
    (a b m : ℕ) (x : Space) : expect C.op (block i a b m x) ≤ expect C.op x :=
  (Fluct.E_expect_le hc hl a m _).trans (Fluct.E_expect_le hc hr b m x)

private def mix (C : Probe AllMode) (x y : Space) (z : AllMode → ℂ) :=
  (C.value z * ‖analyze AllMode x z‖^2 + C.value z * ‖analyze AllMode y z‖^2) / 2

private theorem mix_bound {x y : Space} (h : expect C.op y ≤ expect C.op x) :
    Integrable (mix C x y) (law AllMode) ∧
      (∫ z, mix C x y z ∂law AllMode) ≤ expect C.op x := by
  have hg := diagonal_integrable C.value C.measurable C.bounded
  refine ⟨((hg x).add (hg y)).div_const 2,?_⟩
  have he (v : Space) : (∫ z, C.value z * ‖analyze AllMode v z‖^2 ∂law AllMode) =
      expect C.op v := by rw [expect,Probe.op,diagonal,Complex.ofReal_re]
  unfold mix
  rw [integral_div,integral_add (hg _) (hg _),he,he]
  linarith only [h]

private theorem weighted_young {c f u v r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : u * y = r * a) (hv : v * y = r * b) (hf : |f| ≤ (1+u+v)*c) :
    x * |f| * y ≤ (c*x^2+c*y^2)/2 + r*((c*x^2+c*a^2)/2) + r*((c*x^2+c*b^2)/2) := by
  have h (s : ℝ) : c * (x*s) ≤ (c*x^2 + c*s^2)/2 := by
    nlinarith only [mul_nonneg hc (sq_nonneg (x-s))]
  calc
    _ ≤ x * ((1+u+v)*c) * y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hx) hy
    _ = c * (x*y) + c*x*(u*y) + c*x*(v*y) := by ring
    _ = c * (x*y) + r * (c * (x*a)) + r * (c * (x*b)) := by rw [hu,hv]; ring
    _ ≤ _ := add_le_add (add_le_add (h y) (mul_le_mul_of_nonneg_left (h a) hr))
      (mul_le_mul_of_nonneg_left (h b) hr)

/-- Move the two powers separately onto the fixed output occupations. No moment
of the input vector, or independence of its two traveling modes, is required. -/
theorem E_weighted (hc : ∀ z, 0 ≤ C.value z)
    (hl : ∀ z w, C.value (Function.update z (left i) w) = C.value z)
    (hr : ∀ z w, C.value (Function.update z (right i) w) = C.value z)
    {f : (AllMode → ℂ) → ℝ} {d : ℕ}
    (hf : ∀ z, |f z| ≤ (1 + ‖z (left i)‖^d + ‖z (right i)‖^d) * C.value z)
    (n m : ℕ) (x : Space) :
    ‖∫ z, conj (analyze AllMode x z) * (f z:ℂ) * analyze AllMode (E i n m x) z
        ∂law AllMode‖ ≤ (1 + rise n d + rise n d) * expect C.op x := by
  have hb (a b : ℕ) := mix_bound (block_expect_le hc hl hr a b m x)
  obtain ⟨h0,q0⟩ := hb n n
  obtain ⟨h1,q1⟩ := hb (n+d) n
  obtain ⟨h2,q2⟩ := hb n (n+d)
  have hp := rise_nonneg n d
  have hsum := h0.add'' (h1.const_mul (rise n d))
  refine (norm_integral_le_of_norm_le (hsum.add'' (h2.const_mul (rise n d))) ?_).trans ?_
  · filter_upwards [E_raise_left_norm i n m d x,E_raise_right_norm i n m d x] with z hu hv
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact weighted_young (hc z) hp _ _ _ _ (norm_nonneg _) (norm_nonneg _) hu hv (hf z)
  · rw [integral_add hsum (h2.const_mul _),integral_add h0 (h1.const_mul _),
      integral_const_mul,integral_const_mul,add_mul,add_mul,one_mul]
    exact add_le_add (add_le_add q0 (mul_le_mul_of_nonneg_left q1 hp))
      (mul_le_mul_of_nonneg_left q2 hp)

#print axioms E_commutes
#print axioms block_expect_le
#print axioms E_weighted

end ADM.Quantum.Osgood.Pair
