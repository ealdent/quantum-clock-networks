import WickScaleSignal

/-! An explicit two-point response error for the unitary pulse. -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}

variable (H : Drive s t c f) (e : Catalog) (g : Triad)

/-- A curvature bound determined by two vectors on the Wick core. -/
def errorFactor : ℝ := 2 * (‖H.power e t 1‖ ^ 2 + ‖H.power e t 2‖)

theorem errorFactor_nonneg : 0 ≤ errorFactor H e := by
  unfold errorFactor
  positivity

theorem responseAt_remainder {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ‖responseAt H e g a - responseAt H e g b -
      ((a-b : ℝ) : ℂ) * transition s t c f g‖ ≤ |a-b| * R * errorFactor H e := by
  let X := H.preparation e t
  let v := Torus.state e c t
  let w := g.excited e c t
  let A := fun i => ⟪v,X i⟫_ℂ
  let B := fun i => ⟪w,X i⟫_ℂ
  let K := ‖H.power e t 1‖
  let J := ‖H.power e t 2‖
  let z := transition s t c f g
  have h0 : 0 ≤ R := (abs_nonneg _).trans ha
  have hk : 0 ≤ K := norm_nonneg _
  have hA : A 0 = 1 := by
    unfold A v X
    rw [(H.trials e).start, Binary.self_eq (Torus.unit e c t)]
  have hB : B 0 = 0 := by
    unfold B w X
    rw [(H.trials e).start, ← inner_conj_symm, excited_perp e t c g, map_zero]
  have wall (q : fixed e) (hq : ‖q‖ = 1) (i j : ℝ) :
      ‖⟪q,X i⟫_ℂ - ⟪q,X j⟫_ℂ‖ ≤ |i-j| * K := by
    rw [← inner_sub_right]
    apply (norm_inner_le_norm _ _).trans
    rw [hq, one_mul]
    exact orbit_lipschitz H e i j
  have hAa : ‖A a - A b‖ ≤ |a-b| * K := wall v (Torus.unit e c t) a b
  have hBa : ‖B a - B b‖ ≤ |a-b| * K := wall w (g.unit e c t) a b
  have hAb : ‖A b - 1‖ ≤ R * K := by
    rw [← hA]
    exact (wall v (Torus.unit e c t) b 0).trans (mul_le_mul_of_nonneg_right
      (by simpa only [sub_zero] using hb) hk)
  have hBb : ‖B a‖ ≤ R * K := by
    have h : ‖B a - B 0‖ ≤ |a-0| * K := wall w (g.unit e c t) a 0
    rw [hB, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right ha hk)
  have hres : ‖B a - B b - ((a-b : ℝ):ℂ) * z‖ ≤ |a-b| * (2*R) * J := by
    unfold B w z
    rw [← Bump.read_transition e t H.toBump H.ne g, ← inner_sub_right,
      ← inner_smul_right, ← inner_sub_right, Complex.coe_smul]
    apply (norm_inner_le_norm _ _).trans
    rw [g.unit, one_mul]
    exact orbit_remainder H e ha hb
  have he (i : ℝ) : responseAt H e g i = conj (A i) * B i :=
    (H.trials e).observe_eq H.ne g i
  rw [he, he]
  change ‖conj (A a) * B a - conj (A b) * B b - ((a-b : ℝ):ℂ) * z‖ ≤ _
  rw [show conj (A a) * B a - conj (A b) * B b - ((a-b : ℝ):ℂ) * z =
    conj (A a - A b) * B a + conj (A b - 1) * (B a - B b) +
      (B a - B b - ((a-b : ℝ):ℂ) * z) by rw [map_sub,map_sub,map_one]; ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) hres).trans
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  apply (add_le_add (add_le_add
    (mul_le_mul hAa hBb (norm_nonneg _) (by positivity))
    (mul_le_mul hAb hBa (norm_nonneg _) (by positivity))) (le_refl _)).trans
  change _ ≤ |a-b| * R * (2 * (K ^ 2 + J))
  exact le_of_eq (by ring)

#print axioms responseAt_remainder
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
