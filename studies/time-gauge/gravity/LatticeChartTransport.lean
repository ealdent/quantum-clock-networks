import LatticeChartSpace
import LatticeTTSpan

/-! # Translation of the smooth orthogonality condition and nonlinear ADM constraints -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace
open LocalHessian (sine)
open LatticeTT (Lattice tensor)
open LatticeLift
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

/-- Integration by parts against arbitrary smooth TT fields, including constant tests. -/
theorem cut_removed (p : Lattice) (u : Vec ℝ) (a r : ℝ) :
    Cut (tensor p (LatticeTT.removed p u a) r) := by
  intro B hs ht hd
  have decomp : tensor p (LatticeTT.removed p u a) r =
      lie chart (LatticeTT.shiftVector p u r) delta + (a • sine p r) • delta := by
    have h := LatticeTT.removed_mode p u a r
    rw [tangent_X, Symbol.v, flat_q] at h
    exact congrArg (fun v => (unpack v).1) h
  rw [decomp, pair_add, pair_mul, pair_comm B delta, ht, mul_zero, add_zero, flux_smeared]
  simp only [dot, flux_flat hs, hd, Pi.zero_apply, add_zero, neg_zero, mul_zero,
    Finset.sum_const_zero, map_zero]

private theorem translate_sum (u : Point) (f : I → R) :
    translate u (∑ i, f i) = ∑ i, translate u (f i) := by
  apply eval_ext
  intro x
  simp only [eval_translate, map_sum]

private theorem pair_shift (u : Point) (X Y : Tensor R) :
    pair (shifted u X) (shifted u Y) = translate u (pair X Y) := by
  simp only [pair, shifted, translate_sum, translate_mul]

private theorem trace_shift (u : Point) (X : Tensor R) :
    pair delta (shifted u X) = translate u (pair delta X) := by
  rw [pair_delta, pair_delta, diag, diag, translate_sum]
  rfl

private theorem div_shift (u : Point) (X : Tensor R) (j : I) :
    divT chart (shifted u X) j = translate u (divT chart X j) := by
  simp only [divT, shifted, d_translate, translate_sum]

private theorem cut_shift {X : Tensor R} (hx : Cut X) (u : Point) : Cut (shifted u X) := by
  intro B hs ht hd
  have hb := hx (shifted (-u) B) (fun i j => congrArg (translate (-u)) (hs i j))
    (by rw [trace_shift, ht]; rfl) (by funext j; rw [div_shift, hd]; rfl)
  simpa only [pair, shifted, map_sum, avg_move u] using hb

/-- The difference has zero trace and divergence, so it is itself an admissible TT test. -/
theorem cut_unique {X Y : Tensor R} {u : Point} (hx : Cut X) (hy : Cut Y)
    (sx : Sym X) (sy : Sym Y) (ht : pair delta Y = translate u (pair delta X))
    (hd : ∀ j, divT chart Y j = translate u (divT chart X j)) :
    Y = shifted u X := by
  let B := Y - shifted u X
  have bs : Sym B := fun i j => congrArg₂ (· - ·) (sy i j) (congrArg (translate u) (sx i j))
  have bt : pair delta B = 0 := by
    unfold B
    rw [pair_sub, trace_shift, ht, sub_self]
  have bd : divT chart B = 0 := by
    funext j
    change (∑ i, chart.d i (Y i j - shifted u X i j)) = 0
    simp only [map_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((hd j).trans (div_shift u X j).symm)
  have h : avg (pair B B) = 0 := by
    change avg (pair B (Y - shifted u X)) = 0
    rw [pair_sub, map_sub, hy B bs bt bd, cut_shift hx u B bs bt bd, sub_self]
  have e : packT B = 0 := by
    by_contra hn
    exact (LatticeTT.fields_positive hn).ne' ((field_pair B B).trans h)
  exact sub_eq_zero.mp (show B = 0 from congrArg (fun v => (unpack v).1) e)

private theorem half_shift (u : Point) : translate u (half R) = half R := rfl

private theorem kin_shift (u : Point) (q P : Tensor R) :
    kin (shifted u q) (shifted u P) (shifted u P) = translate u (kin q P P) := by
  have hb : both (shifted u q) (shifted u P) = shifted u (both q P) := by
    funext i j
    simp only [both, shifted, translate_sum, translate_mul]
  rw [kin, hb, pair_shift, pair_shift, kin, translate_sub, translate_mul, half_shift,
    translate_mul]

variable {z w : Q} {u : Point}

private theorem volume_shift (hq : (g w).q = shifted u (g z).q) :
    (g w).v = translate u (g z).v := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (g w).q)) = Real.sqrt (eval (x+u) (det (g z).q))
  rw [hq]
  rfl

private theorem inverse_volume_shift (hq : (g w).q = shifted u (g z).q) :
    (g w).w = translate u (g z).w := by
  apply eval_ext
  intro x
  change (eval x (g w).v)⁻¹ = (eval (x+u) (g z).v)⁻¹
  rw [volume_shift hq, eval_translate]

private theorem inverse_shift (hq : (g w).q = shifted u (g z).q) :
    (g w).b = shifted u (g z).b := by
  have hi : act (shifted u (g z).b) (g w).q = delta := by
    rw [hq]
    have h : act (shifted u (g z).b) (shifted u (g z).q) = shifted u (act (g z).b (g z).q) := by
      funext i j
      simp only [act, shifted, translate_sum, translate_mul]
    rw [h, (g z).inverse]
    funext i j
    by_cases e : i = j <;> simp only [shifted, delta, e, if_true, if_false] <;> rfl
  calc
    (g w).b = act (act (shifted u (g z).b) (g w).q) (g w).b := by rw [hi, delta_act]
    _ = shifted u (g z).b := by rw [act_assoc, (g w).reverse, act_delta]

private theorem connection_shift (hq : (g w).q = shifted u (g z).q) (k i j : I) :
    (g w).G k i j = translate u ((g z).G k i j) := by
  change levi chart (g w).q (g w).b k i j = translate u (levi chart (g z).q (g z).b k i j)
  rw [hq, inverse_shift hq]
  simp only [levi, firstKind, shifted, translate_sum, translate_mul, translate_sub,
    translate_add, half_shift, d_translate]

private theorem curvature_shift (hq : (g w).q = shifted u (g z).q) :
    (g w).ric = translate u (g z).ric := by
  have hr : ricci chart (g w).G = shifted u (ricci chart (g z).G) := by
    funext i j
    simp only [ricci, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, dT, trace, diag, slice, act, jac, shifted, connection_shift hq,
      translate_sum, translate_mul, translate_add, translate_sub, ← d_translate]
  rw [Metric.ric, Metric.ric, hr, inverse_shift hq, pair_shift]

theorem scalar_shift (hq : (g w).q = shifted u (g z).q) (d : ℝ) (P : Tensor R) :
    scalarEq w d (shifted u P) = translate u (scalarEq z d P) := by
  rw [scalarEq, scalarEq, hq, pair_shift, kin_shift, inverse_volume_shift hq,
    volume_shift hq, curvature_shift hq, translate_sub, translate_smul, translate_sub,
    translate_mul, translate_mul]

theorem vector_shift (hq : (g w).q = shifted u (g z).q) (P : Tensor R) (i : I) :
    vectorEq w (shifted u P) i = translate u (vectorEq z P i) := by
  have hf : flux (g w).q (shifted u P) i = translate u (flux (g z).q P i) := by
    rw [hq]
    simp only [flux, shifted, translate_sum, translate_mul, translate_sub, translate_add,
      ← d_translate]
  rw [vectorEq, vectorEq, hf, LatticeExact.center, LatticeExact.center, avg_translate,
    translate_smul, translate_sub, translate_smul]
  rfl

#print axioms cut_removed
#print axioms cut_unique
#print axioms scalar_shift
#print axioms vector_shift
end ADM.Quantum.LatticeChart
