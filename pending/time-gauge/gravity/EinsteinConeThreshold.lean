import EinsteinConeTail
import EinsteinConeUpper

/-! # The endpoint for radial decay on arbitrarily shaped ordered triples -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Filter Flow.DeSitter.Torus
open Real
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000
open EinsteinVertex.Collinear
open scoped Topology InnerProductSpace

private theorem triple_le (T : Triple) : T.prod ≤ T.sum^3 := by
  have hx := T.hx
  have hy := T.hy
  have hz := T.hz
  have h := T.positive
  rw [Triple.prod,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (by unfold Triple.sum; linarith)
    (by unfold Triple.sum; linarith) hy.le h.le) (by unfold Triple.sum; linarith)
    hz.le (mul_nonneg h.le h.le)

/-- Sharp threshold for the positive series, including arbitrarily soft legs. -/
theorem threshold (e : Catalog) (r : ℝ) :
    Summable (fun g : Ordered e =>
      1 / ((frequencies g.val).sum ^ r * (frequencies g.val).prod)) ↔ 3 < r := by
  refine ⟨?_,upper_rpow e⟩
  intro hs
  by_contra! he
  refine weight_test e _ (R := 1) one_pos ?_ hs
  intro g _ _ _ _ h
  let T := frequencies (Burst.orient e g).val
  have heq : T.sum = (frequencies g).sum := orient_sum _ _
  rw [← heq] at h ⊢
  have hp := T.positive
  have hv : 0 < T.prod := mul_pos (mul_pos T.hx T.hy) T.hz
  change 1 / T.sum^6 ≤ 1 / (T.sum^r * T.prod)
  apply one_div_le_one_div_of_le (by positivity)
  have hr : T.sum^r ≤ T.sum^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (by exact_mod_cast he)
  calc
    _ ≤ T.sum^3 * T.sum^3 :=
      mul_le_mul hr (triple_le T) hv.le (by positivity)
    _ = _ := by ring

variable (e : Catalog) (B : Ordered e → ℂ) {C R : ℝ}

/-- A lower bound at the critical amplitude S⁻³ already excludes square summability. -/
theorem critical (hC : 0 < C)
    (h : ∀ g : Triad, (frequencies g).sum / 10 ≤ (frequencies g).x →
      (frequencies g).sum / 10 ≤ (frequencies g).y →
      (frequencies g).sum / 10 ≤ (frequencies g).z →
      (1/200:ℝ) * (frequencies g).sum ^ 2 ≤ |V g| → R ≤ (frequencies g).sum →
      C / (frequencies g).sum ^ 3 ≤ ‖B (Burst.orient e g)‖) :
    ¬ Summable (fun g => ‖B g‖^2) := by
  apply weight_test e _ (R := R) (sq_pos_of_pos hC)
  intro g x y z v hr
  have hp := (frequencies g).positive
  have b := pow_le_pow_left₀ (by positivity) (h g x y z v hr) 2
  rwa [div_pow,← pow_mul,show 3*2 = 6 from rfl] at b

theorem nonsummable (hC : 0 < C)
    (h : ∀ g : Triad, (frequencies g).sum / 10 ≤ (frequencies g).x →
      (frequencies g).sum / 10 ≤ (frequencies g).y →
      (frequencies g).sum / 10 ≤ (frequencies g).z →
      (1/200:ℝ) * (frequencies g).sum ^ 2 ≤ |V g| → R ≤ (frequencies g).sum →
      C / ((frequencies g).sum ^ 2 * Real.sqrt (frequencies g).sum) ≤ ‖B (Burst.orient e g)‖) :
    ¬ Summable (fun g => ‖B g‖^2) := by
  apply critical e B (R := max 1 R) hC
  intro g x y z v hr
  obtain ⟨h₁,hR⟩ := max_le_iff.mp hr
  have hp := (frequencies g).positive
  have hs : Real.sqrt (frequencies g).sum ≤ (frequencies g).sum :=
    Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  refine le_trans ?_ (h g x y z v hR)
  exact div_le_div_of_nonneg_left hC.le (by positivity)
    (by rw [pow_succ _ 2]; exact mul_le_mul_of_nonneg_left hs (by positivity))

#print axioms threshold
#print axioms critical
#print axioms nonsummable

end ADM.Quantum.HJ.TensorCubic.Shell
