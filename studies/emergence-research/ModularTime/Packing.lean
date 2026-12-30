import ModularTime.SignalCurvature

/-! Weighted packing for arbitrary dimension and multiplicity. The
proof uses the actual cosine zeros only on nonorthogonal pairs. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
noncomputable section
variable {I J T : Type} [Fintype J] [Fintype T] {A : Dates T}
  {x : I → ℝ} {u : I → J → ℂ} {d r : ℝ}

theorem Gap.envelope (g : Gap A x u d) (h : d ≤ 3/40)
    (s : Finset I) (c : I → ℂ) (a : cutoff ≤ r) (inside : ∀ i ∈ s, |x i| ≤ r) :
    size (combine s u c) ≤ (2+68*d^2*r^3)*sq s c := by
  have pr : 0 < r := lt_trans zero_lt_one (cutoff_pos.trans_le a)
  have aux := twice_averaged (response s u x c 0) (response s u x c 1)
    (response s u x c 2) (response_der s u x c 0) (response_der s u x c 1)
    (g.sym_mean s c) (fun t => g.curved s c t pr inside)
    (by intro t; rw [response_zero]; exact nonneg _)
  rw [response_zero,show twist x c 0 = c by funext i;simp [twist,phase]] at aux
  have v : A.slack ≤ 5/2*d := by
    have m := A.concentrate (by linarith [g.lo] : 1 ≤ 1+d) (g.root (by linarith))
    rw [add_sub_cancel_left] at m
    exact m.trans (mul_le_mul_of_nonneg_right (by nlinarith [pi_pos,pi_lt_d2]) g.lo)
  have y : A.slack^2 ≤ 25/4*d^2 := by
    linarith only [pow_le_pow_left₀ A.slack_pos v 2]
  have z : 4*(2*r+1)*A.slack^2 ≤ 68*r*d^2 := by
    unfold cutoff at a
    linarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ 4*(2*r+1) by positivity),
      mul_le_mul_of_nonneg_right a (sq_nonneg d),sq_nonneg d]
  linarith only [aux,mul_le_mul_of_nonneg_right z (mul_nonneg (sq_nonneg r) (nnsq s c))]

variable [Fintype I]

theorem Gap.near_weight (g : Gap A x u d) (h : d ≤ 3/40) (b : J → ℂ) (pb : 0 < size b) :
    Near x (fun i => weights u b i / size b) d := by
  intro r a
  rw [← sum_div,div_le_iff₀ pb]
  have pr : 0 < r := lt_trans zero_lt_one (cutoff_pos.trans_le a)
  exact analyze _ _ _ (by positivity) (fun c => g.envelope h _ c a
    (fun _ hi => (mem_filter.mp hi).2))

omit [Fintype I] in
theorem Gap.packing (g : Gap A x u d) (b : J → ℂ) (pb : 0 < size b) :
    Packed x (fun i => weights u b i / size b) (1+d) := by
  intro s h
  rw [partMass,← sum_div,div_le_one pb]
  exact g.bin s b h

theorem Gap.central (g : Gap A x u d) (b : J → ℂ) (pb : 0 < size b) :
    Central x (fun i => weights u b i / size b) d := by
  rw [Central,← sum_div,div_le_iff₀ pb]
  exact g.center b

theorem Gap.gaussian (g : Gap A x u d) {k B : ℝ} (hk : 2 ≤ k) (h : Majorant k B)
    (b : J → ℂ) : ∑ i, kernel k (x i) * weights u b i ≤
      (B-d/1000*kernel (k-2) 1)*size b := by
  rcases (nonneg b).eq_or_lt with z|p
  · have y (i) : weights u b i = 0 := by
      unfold weights
      exact (show ‖row b (u i)‖^2 ≤ size b * size (u i) from cauchy _ _).trans
        (by rw [← z,zero_mul]) |>.antisymm (sq_nonneg _)
    simp [y,← z]
  have m := Mixed.gaussian hk g.lo g.hi h (g.packing b p)
    (fun i => div_nonneg (sq_nonneg _) p.le) (g.central b p) (fun v => g.near_weight v b p)
  have e (i) : weights u b i / size b * kernel k (x i) =
      kernel k (x i) * weights u b i / size b := by rw [div_mul_eq_mul_div,mul_comm]
  simp_rw [e] at m
  rw [← sum_div,← le_sub_iff_add_le,div_le_iff₀ p] at m
  exact m

end
end ModularTime.Mixed
