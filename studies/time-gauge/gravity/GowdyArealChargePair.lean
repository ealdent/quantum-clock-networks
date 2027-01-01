import GowdyArealChargeBase

/-! # Nondegeneracy of the periodic Cauchy pairing on smooth data -/
noncomputable section
namespace ADM.Gowdy.ArealCharge
open Cauchy Real Filter Set
open scoped ContDiff Topology ENat
set_option maxHeartbeats 920000
set_option maxRecDepth 2600

variable {d h v z : Data}

theorem omega_flip (d h : Data) : Data.omega d h = -Data.omega h d := by
  rw [Data.omega, Data.omega, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun _ _ => ?_
  ring

theorem omega_self (d : Data) : Data.omega d d = 0 := by
  linarith only [omega_flip d d]

theorem omega_scale (a : ℝ) (d h : Data) :
    Data.omega (scale a d) h = a * Data.omega d h := by
  rw [Data.omega, Data.omega, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun _ _ => ?_
  simp only [scale]
  ring

theorem omega_line (d h v : Data) (a : ℝ) :
    Data.omega (line d h a) v = Data.omega d v + a * Data.omega h v := by
  have hc (e : Data) : Continuous (fun x => e.g x * v.p x - e.p x * v.g x) :=
    (e.g2.continuous.mul v.p1.continuous).sub (e.p1.continuous.mul v.g2.continuous)
  unfold Data.omega
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    ((hc d).intervalIntegrable _ _)
    ((continuous_const (y := a) |>.mul (hc h)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun _ _ => ?_
  simp only [line]
  ring

theorem omega_line_right (d h v : Data) (a : ℝ) :
    Data.omega v (line d h a) = Data.omega v d + a * Data.omega v h := by
  rw [omega_flip, omega_line, omega_flip d, omega_flip h]
  ring

private def turn (v : Data) (hv : Smooth v) : Data where
  g x := -v.p x
  p := v.g
  g2 := hv.p.neg.of_le (WithTop.coe_le_coe.mpr le_top)
  p1 := v.g2.of_le (by norm_num)

private theorem turn_smooth (hv : Smooth v) : Smooth (turn v hv) :=
  ⟨⟨fun x => congrArg Neg.neg (hv.circle.2 x), hv.circle.1⟩, hv.p.neg, hv.g⟩

/-- A smooth test with exchanged components detects the full squared norm.
Periodicity promotes vanishing on one integration interval to the entire cover. -/
theorem nondegenerate (hv : Smooth v)
    (h : ∀ e : Data, Smooth e → Data.omega v e = 0) : v = zero := by
  let f := fun x => v.g x ^ 2 + v.p x ^ 2
  have he : (∫ x in 0..2*π, f x) = 0 := by
    refine Eq.trans ?_ (h (turn v hv) (turn_smooth hv))
    rw [Data.omega]
    refine intervalIntegral.integral_congr fun _ _ => ?_
    simp only [turn, f]
    ring
  have hc : Continuous f := (v.g2.continuous.pow 2).add (v.p1.continuous.pow 2)
  have hp : Function.Periodic f (2*π) := by
    intro x
    simp only [f, hv.circle.1 x, hv.circle.2 x]
  have hn (x : ℝ) : 0 ≤ f x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hx (x : ℝ) : f x = 0 := by
    obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos x
    rw [hxy]
    by_contra hne
    have hpos := intervalIntegral.integral_pos Real.two_pi_pos hc.continuousOn
      (fun z _ => hn z) ⟨y, ⟨hy.1,hy.2.le⟩, lt_of_le_of_ne (hn y) (Ne.symm hne)⟩
    exact hpos.ne' he
  apply Data.ext
  · intro x
    change v.g x = 0
    have hx' := hx x
    unfold f at hx'
    nlinarith only [hx', sq_nonneg (v.p x)]
  intro x
  change v.p x = 0
  have hx' := hx x
  unfold f at hx'
  nlinarith only [hx', sq_nonneg (v.g x)]

theorem eq_scale_of_pairing (hv : Smooth v) (hz : Smooth z) (a : ℝ)
    (h : ∀ e : Data, Smooth e → Data.omega v e = a * Data.omega z e) :
    v = scale a z := by
  have he : line v z (-a) = zero := by
    apply nondegenerate (hv.affine hz (-a))
    intro e he
    rw [omega_line, h e he]
    ring
  apply Data.ext
  · intro x
    have hg := congrArg (fun w : Data => w.g x) he
    simp only [line, zero] at hg
    simp only [scale]
    linarith only [hg]
  intro x
  have hp := congrArg (fun w : Data => w.p x) he
  simp only [line, zero] at hp
  simp only [scale]
  linarith only [hp]

theorem generator_unique (hd : Smooth d) (hv : Smooth v)
    (h : ∀ e : Data, Smooth e →
      HasDerivAt (fun t => (line d e t).momentum) (Data.omega v e) 0) :
    v = generator d hd := by
  have he := eq_scale_of_pairing hv (smooth_generator hd) 1 (fun e he => by
    rw [one_mul]
    exact (h e he).unique (momentum_deriv hd he.circle))
  rw [he]
  exact Data.ext (fun _ => one_mul _) (fun _ => one_mul _)

#print axioms omega_flip
#print axioms omega_self
#print axioms omega_scale
#print axioms omega_line
#print axioms omega_line_right
#print axioms nondegenerate
#print axioms eq_scale_of_pairing
#print axioms generator_unique
end ADM.Gowdy.ArealCharge
