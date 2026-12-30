import TorusFluctUnitRaise
import TorusFluctUnitRest

/-! # Polynomial remainder control by a spectator expectation -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (law analyze diagonal diagonal_integrable)

private def mix (C : Probe AllMode) (x y : Space) (z : AllMode → ℂ) :=
  (C.value z * ‖analyze AllMode x z‖^2 + C.value z * ‖analyze AllMode y z‖^2) / 2

private theorem mix_bound {i : AllMode} {C : Probe AllMode} (hc : ∀ z, 0 ≤ C.value z)
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z) (n m : ℕ) (x : Space) :
    Integrable (mix C x (E i n m x)) (law AllMode) ∧
      (∫ z, mix C x (E i n m x) z ∂law AllMode) ≤ expect C.op x := by
  have hg := diagonal_integrable C.value C.measurable C.bounded
  refine ⟨((hg x).add (hg (E i n m x))).div_const 2,?_⟩
  have he (y : Space) : (∫ z, C.value z * ‖analyze AllMode y z‖^2 ∂law AllMode) =
      expect C.op y := by rw [expect,Probe.op,diagonal,Complex.ofReal_re]
  unfold mix
  rw [integral_div,integral_add (hg _) (hg _),he,he]
  linarith only [E_expect_le hc hi n m x]

private theorem weighted_young {C B r f : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (x y v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : B * y = r * v) (hf : |f| ≤ (1+B)*C) :
    x * |f| * y ≤ (C*x^2 + C*y^2)/2 + r*((C*x^2 + C*v^2)/2) := by
  have h (a : ℝ) : C * (x*a) ≤ (C*x^2+C*a^2)/2 := by
    nlinarith only [mul_nonneg hC (sq_nonneg (x-a))]
  calc
    _ ≤ x * ((1+B)*C) * y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hx) hy
    _ = C * (x*y) + C * x * (B*y) := by ring
    _ = C * (x*y) + r * (C * (x*v)) := by rw [he]; ring
    _ ≤ _ := add_le_add (h y) (mul_le_mul_of_nonneg_left (h v) hr)

/-- Put the full polynomial on the fixed output slot. No moment of the input
is required, and the probe may depend on infinitely many other coordinates. -/
theorem E_weighted {i : AllMode} {C : Probe AllMode} (hc : ∀ z, 0 ≤ C.value z)
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    {f : (AllMode → ℂ) → ℝ} {k : ℕ}
    (hf : ∀ z, |f z| ≤ (1 + ‖z i‖^k) * C.value z) (n m : ℕ) (x : Space) :
    ‖∫ z, conj (analyze AllMode x z) * (f z:ℂ) * analyze AllMode (E i n m x) z
        ∂law AllMode‖ ≤ (1 + rise n k) * expect C.op x := by
  obtain ⟨h1,q1⟩ := mix_bound hc hi n m x
  obtain ⟨h2,q2⟩ := mix_bound hc hi (n+k) m x
  have hr := rise_nonneg n k
  refine (norm_integral_le_of_norm_le (h1.add'' (h2.const_mul (rise n k))) ?_).trans ?_
  · filter_upwards [E_raise_norm i n m k x] with z hz
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact weighted_young (hc z) hr _ _ _ (norm_nonneg _) (norm_nonneg _) hz (hf z)
  · rw [integral_add h1 (h2.const_mul _),integral_const_mul,add_mul,one_mul]
    exact add_le_add q1 (mul_le_mul_of_nonneg_left q2 hr)

#print axioms E_weighted

end ADM.Quantum.Osgood.Fluct
