import TorusGravitonOpForm

/-! # Testing the pair quadratic in the full occupation basis -/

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

open AntiWick.Infinite (law analyze resolution)
open Fluct (slotStep)
variable {i : Site} {r : AllOcc}

private theorem pairing_int (x y : Space) :
    Integrable (fun z => conj (analyze AllMode x z) * analyze AllMode y z) (law AllMode) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (analyze AllMode x) (analyze AllMode y)).congr ?_
  exact ae_of_all _ fun _ => RCLike.inner_apply' _ _

private theorem form_pair (k t : ℝ) (w y u v : ℂ) :
    conj u * (form k t w y:ℂ) * v =
      (A k t:ℂ) * (conj (conj w * u) * (conj w * v) + conj (conj y * u) * (conj y * v)) +
      (B k t:ℂ) * (conj u * (conj (w*y) * v) + conj (conj (w*y) * u) * v) := by
  rw [form,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.re_eq_add_conj,
    ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.mul_conj]
  simp only [map_mul,starRingEnd_self_apply]
  ring

/-- The number terms raise the same slot on both sides of the inner product.
The two off-diagonal terms raise both slots on one side or the other. -/
theorem formImage_test (hl : left i ∉ r) (hr : right i ∉ r)
    (k t : ℝ) (n m a b : ℕ) (y : Space) :
    ⟪testVector i a b r,formImage i k t n m y⟫_ℂ =
      (A k t:ℂ) * (((slotStep a:ℂ) * slotStep n) *
        ⟪testVector i (a+1) b r,block i (n+1) n m y⟫_ℂ +
        ((slotStep b:ℂ) * slotStep n) * ⟪testVector i a (b+1) r,block i n (n+1) m y⟫_ℂ) +
      (B k t:ℂ) * (((n:ℂ)+1) * ⟪testVector i a b r,E i (n+1) m y⟫_ℂ +
        ((slotStep a:ℂ) * slotStep b) * ⟪testVector i (a+1) (b+1) r,E i n m y⟫_ℂ) := by
  have h1 := (pairing_int (testVector i (a+1) b r) (block i (n+1) n m y)).const_mul
    ((slotStep a:ℂ) * slotStep n)
  have h2 := (pairing_int (testVector i a (b+1) r) (block i n (n+1) m y)).const_mul
    ((slotStep b:ℂ) * slotStep n)
  have h3 := (pairing_int (testVector i a b r) (E i (n+1) m y)).const_mul ((n:ℂ)+1)
  have h4 := (pairing_int (testVector i (a+1) (b+1) r) (E i n m y)).const_mul
    ((slotStep a:ℂ) * slotStep b)
  rw [formImage_form,← resolution,← resolution,← resolution,← resolution,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add h1 h2,← integral_add h3 h4,← integral_const_mul,← integral_const_mul,
    ← integral_add ((h1.add'' h2).const_mul _) ((h3.add'' h4).const_mul _)]
  apply integral_congr_ae
  filter_upwards [test_raise_left hl a b,test_raise_right hr a b,test_raise_pair hl hr a b,
    block_raise_left i n n m y,block_raise_right i n n m y,E_raise_pair i n m y]
    with z hu hv hw hx hy hz
  rw [show block i n n m = E i n m from rfl] at hx hy
  rw [form_pair,hu,hv,hw,hx,hy,hz]
  simp only [map_mul,Complex.conj_ofReal]
  ring

#print axioms formImage_test

end ADM.Quantum.Osgood.Pair
