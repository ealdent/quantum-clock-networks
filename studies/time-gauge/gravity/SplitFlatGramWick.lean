import SplitFlatGramBase

/-! # Second and fourth moments of the transverse traceless test -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

open SplitWick.Wave.Cube (frame)

private theorem phi_symm (a : Addr n Slot) (v w : Repeat.State) :
    Grid.gram ((Fock n).φ a v) w = Grid.gram v ((Fock n).φ a w) := by
  rw [← Family.W_one]
  exact Wave.Frame.wick_symmetric _ _ _ _

theorem gram_test (x : Cell n) (v w : Repeat.State) :
    Grid.gram (test x v) w = Grid.gram v (test x w) := by
  rw [test, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_add_neg, sub_eq_add_neg,
    ← neg_one_smul ℂ ((Fock n).φ (x,(2,2),false) v),
    ← neg_one_smul ℂ ((Fock n).φ (x,(2,2),false) w),
    Grid.gram_add_left, Grid.gram_add_right,
    Grid.gram_smul_left, Grid.gram_smul_right, map_neg, map_one, phi_symm, phi_symm]

private theorem vac_two (a b : Addr n Slot) :
    vacuum ((Fock n).φ a * (Fock n).φ b) = (Fock n).C a b := by
  rw [vact, Module.End.mul_apply, Fock, W.system, Wave.Frame.two_point, Wave.Frame.family_C]

private theorem raw_qq (x y : Cell n) (i k : I) :
    vacuum ((Fock n).φ (x,(i,i),false) * (Fock n).φ (y,(k,k),false)) =
      if x = y ∧ i = k then (count n : ℂ) / 2 else 0 := by
  have hr : ((frame (n+1)).t : ℂ)^2 = (count n : ℂ) / 2 := by
    change (Wave.Cube.siteScale (n+1) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Wave.Cube.siteScale_sq, count]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [vac_two, Fock, W.system, Wave.Frame.family_C]
  simp only [Grid.C, Prod.mk.injEq, and_self, hr]

theorem test_two (x y : Cell n) :
    vacuum (test x * test y) = if x = y then (count n : ℂ) else 0 := by
  have h : (1 : I) ≠ 2 := by decide
  simp only [test, sub_mul, mul_sub, map_sub, raw_qq]
  split <;> simp_all [Ne.symm h]

private def Four (a b c d : Repeat.End) : Prop :=
  vacuum (a * (b * (c * d))) =
    vacuum (a*b) * vacuum (c*d) + vacuum (a*c) * vacuum (b*d) + vacuum (a*d) * vacuum (b*c)

private theorem raw_four (a b c d : Addr n Slot) :
    Four ((Fock n).φ a) ((Fock n).φ b) ((Fock n).φ c) ((Fock n).φ d) := by
  have h : vacuum ((Fock n).W [a,b,c,d]) = 0 := by
    rw [vact, Fock, W.system, Wave.Frame.vacuum]
  have ho : vacuum (1 : Repeat.End) = 1 := by
    rw [vact, Module.End.one_apply, Grid.gram_unit, MvPolynomial.coeff_zero_one]
  simp only [Family.W_cons, Family.W_nil, contract_cons, contract_nil, add_zero, sub_zero,
    mul_sub, mul_add, mul_smul_comm, mul_one, map_sub, map_add, map_smul, smul_eq_mul,
    vac_two, ho, mul_zero] at h
  simp only [Four, vac_two]
  linear_combination h

private theorem Four.sub₁ {a e b c d : Repeat.End} (h : Four a b c d) (k : Four e b c d) :
    Four (a - e) b c d := by
  simp only [Four, sub_mul, map_sub] at *
  rw [h, k]
  abel

private theorem Four.sub₂ {a e b c d : Repeat.End} (h : Four a b c d) (k : Four a e c d) :
    Four a (b - e) c d := by
  simp only [Four, sub_mul, mul_sub, map_sub] at *
  rw [h, k]
  abel

private theorem Four.sub₃ {a e b c d : Repeat.End} (h : Four a b c d) (k : Four a b e d) :
    Four a b (c - e) d := by
  simp only [Four, sub_mul, mul_sub, map_sub] at *
  rw [h, k]
  abel

private theorem Four.sub₄ {a e b c d : Repeat.End} (h : Four a b c d) (k : Four a b c e) :
    Four a b c (d - e) := by
  simp only [Four, sub_mul, mul_sub, map_sub] at *
  rw [h, k]
  abel

theorem test_four (a b c d : Cell n) :
    vacuum (test a * (test b * (test c * test d))) =
      vacuum (test a * test b) * vacuum (test c * test d) +
      vacuum (test a * test c) * vacuum (test b * test d) +
      vacuum (test a * test d) * vacuum (test b * test c) := by
  change Four (test a) (test b) (test c) (test d)
  unfold test
  apply Four.sub₁ <;> apply Four.sub₂ <;> apply Four.sub₃ <;> apply Four.sub₄ <;>
    exact raw_four _ _ _ _

#print axioms gram_test
#print axioms test_two
#print axioms test_four

end ADM.Split.FlatPair
