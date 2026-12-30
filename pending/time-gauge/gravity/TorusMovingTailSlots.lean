import TorusMovingControl

/-! # Same-scale chart coordinates from the moving comparison energy -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball)
open TorusAtlas.Clip (Window domain domain_iff)
open LatticeAtlas (atomTT envelope envelope_pos)
open TensorForm (Index K_pos K_ge_one)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {s c a K : ℝ} {u : Atlas s c} {d z : Input}

/-- Each shear pair is a nonnegative summand in the comparison. -/
theorem Control.shear_slot (h : Control u d z K) (j : Fin 5) :
    qGap d z j ^ 2 ≤ K * energy u d z ∧ pGap d z j ^ 2 ≤ K * energy u d z := by
  have hj : qGap d z j ^ 2 + pGap d z j ^ 2 ≤ shearGap d z :=
    Finset.single_le_sum (f := fun i => qGap d z i ^ 2 + pGap d z i ^ 2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans (hj.trans h.shear),
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hj.trans h.shear)⟩

/-- On a common scale the actual momentum difference reads out the free
coefficient difference with a single scale factor. -/
theorem momentum_slot (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1)
    (i : Index) :
    avg (pair (atomTT i) (momentum u d z)) =
      exp (-(2*z.1)) * LatticeAtlas.coefficient (d.2.2.2 - z.2.2.2) i := by
  rw [momentum,pair_sub,map_sub,(TorusAtlas.Complementary.actual_reads hd).2,
    (TorusAtlas.Complementary.actual_reads hz).2,hr,← mul_sub]
  simp only [LatticeAtlas.coefficient,BoundedContinuousFunction.sub_apply,mul_sub]

theorem Control.gradient (h : Control u d z K) :
    G (displacement d z) ≤ K * sqrt (energy u d z) :=
  (le_add_of_nonneg_left (M_nonneg _)).trans h.first

/-- The constant is independent of the label before removal of its envelope. -/
theorem Control.slot (h : Control u d z K) (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hr : d.1 = z.1) (i : Index) :
    |TensorForm.K i * LatticeAtlas.coefficient (d.2.1.2 - z.2.1.2) i| ≤
      K * sqrt (energy u d z) ∧
    |exp (-(2*z.1)) * LatticeAtlas.coefficient (d.2.2.2 - z.2.2.2) i| ≤
      K * (1 + TensorForm.K i) * sqrt (energy u d z) := by
  constructor
  · refine le_trans ?_ h.gradient
    apply le_of_sq_le_sq _ (G_nonneg _)
    rw [sq_abs,G_sq,TorusStaticCurv.energy_pair,displacement]
    have hs := Osgood.modalSlope_hasSum (d.2.1 - z.2.1)
    exact (hs.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq
  · rw [← momentum_slot hd hz hr]
    simpa only [H1,slot_M,slot_G] using h.weak (atomTT i)

/-- The same-scale restriction supplies the remaining coordinate once all
ten shears and the two full sequences have been recovered. -/
theorem Control.eq_of_energy_eq_zero (h : Control u d z K) (hd : Ball s u.t d)
    (hz : Ball s u.t z) (hr : d.1 = z.1) (he : energy u d z = 0) : d = z := by
  have hs (j : Fin 5) : d.2.1.1 j = z.2.1.1 j ∧ d.2.2.1 j = z.2.2.1 j := by
    have hj := h.shear_slot j
    rw [he,mul_zero] at hj
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj.1 (sq_nonneg _))),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj.2 (sq_nonneg _)))⟩
  have hw (i : Index) : d.2.1.2 i = z.2.1.2 i ∧ d.2.2.2 i = z.2.2.2 i := by
    have hi := h.slot hd hz hr i
    simp only [he,Real.sqrt_zero,mul_zero,abs_nonpos_iff,LatticeAtlas.coefficient,
      BoundedContinuousFunction.sub_apply,mul_eq_zero,(K_pos i).ne',
      (Real.exp_pos _).ne',(envelope_pos i).ne',false_or,sub_eq_zero] at hi
    exact hi
  exact Prod.ext hr (Prod.ext
    (Prod.ext (funext fun j => (hs j).1) (BoundedContinuousFunction.ext fun i => (hw i).1))
    (Prod.ext (funext fun j => (hs j).2) (BoundedContinuousFunction.ext fun i => (hw i).2)))

private theorem remove_weight {b v t B D E : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : |t * (b*v)| ≤ B * sqrt E) (hd : 1 ≤ D*t) :
    v^2 ≤ (D*B/b)^2 * E := by
  have hv : |v| ≤ D*B/b * sqrt E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    calc
      _ ≤ D*t * (|v| * b) := le_mul_of_one_le_left (by positivity) hd
      _ = D * |t * (b*v)| := by rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hb]; ring
      _ ≤ D * (B * sqrt E) := mul_le_mul_of_nonneg_left h hD
      _ = _ := by ring
  simpa only [sq_abs,mul_pow,Real.sq_sqrt hE] using pow_le_pow_left₀ (abs_nonneg _) hv 2

theorem scale_bound (hz : z ∈ domain s a) : 1 ≤ exp (2*(s+a)) * exp (-(2*z.1)) := by
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith only [(abs_le.mp (domain_iff.mp hz).1).2]

/-- One constant for both raw chart coordinates of each fixed label, on
the entire closed window. No uniform reciprocal envelope is assumed. -/
theorem slot_bounds (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    ∀ i : Index, ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 →
      (d.2.1.2 i - z.2.1.2 i)^2 ≤ C * energy u d z ∧
      (d.2.2.2 i - z.2.2.2 i)^2 ≤ C * energy u d z := by
  intro i
  let B := K * (1+TensorForm.K i)
  let D := exp (2*(s+a))
  refine ⟨max ((1*K/envelope i)^2) ((D*B/envelope i)^2),
    (sq_pos_of_pos (div_pos (mul_pos one_pos (zero_lt_one.trans_le hk)) (envelope_pos i))).le.trans
      (le_max_left _ _),?_⟩
  intro d hd z hz hr
  have h := hC d hd z hz hr
  have hi := h.slot (w.inside d hd) (w.inside z hz) hr i
  exact ⟨(remove_weight (envelope_pos i) (K_pos i) zero_le_one h.pos hi.1
      (by rw [one_mul]; exact K_ge_one i)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h.pos),
    (remove_weight (envelope_pos i) (Real.exp_pos _) (Real.exp_pos _).le h.pos hi.2
      (scale_bound hz)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.pos)⟩

#print axioms Control.shear_slot
#print axioms momentum_slot
#print axioms Control.gradient
#print axioms Control.slot
#print axioms Control.eq_of_energy_eq_zero
#print axioms scale_bound
#print axioms slot_bounds
end ADM.Quantum.Motion.Moving
