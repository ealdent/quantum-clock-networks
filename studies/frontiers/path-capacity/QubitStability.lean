import Frontiers.path_capacity.extensions.QubitInputEntropy

/-! Quantitative stability on a finite arc. A small Holevo deficit
bounds both the excess mean projection and the transverse imbalance. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

theorem rise {a b : ℝ} (x : a ∈ Set.Icc (0:ℝ) 1) (y : b ∈ Set.Icc (0:ℝ) 1) (e : a ≤ b) :
    b - a ≤ 2 * (ent b - ent a) := by
  rcases e.eq_or_lt with u|u
  · rw [u,sub_self,sub_self,mul_zero]
  obtain ⟨q,h,g⟩ := exists_hasDerivAt_eq_slope ent (fun t => slope (rad t)) u
    ent_cont.continuousOn (fun t ht => d_ent
      ⟨x.1.trans_lt ht.1,ht.2.trans_le y.2⟩)
  have v := rad_in (show q ∈ Set.Ioo (0:ℝ) 1 from ⟨x.1.trans_lt h.1,h.2.trans_le y.2⟩)
  have t : 1/2 ≤ slope (rad q) :=
    (le_div_iff₀ (show 0 < 4*rad q by linarith [v.1])).mpr (by linarith [(ratio_box v).1])
  rw [g] at t
  linarith [(le_div_iff₀ (sub_pos.mpr u)).mp t]

variable {L : ℝ} {n : ℕ} (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}
variable (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (l : cost R ≤ L) (hi : L ≤ π/2)
include hp sp l hi

theorem stability :
    (C R p L)^2 - cos L ^ 2 + (S R p L)^2 ≤ 2 * (pairInfo (cos L) - R.chi hp) := by
  have u := projection_bound R hp sp l hi
  have v := rise (domain R hp sp) (square_range L) (by linarith)
  rw [endpoint (nonneg R l) hi] at v
  linarith [entropy_bound R hp sp,chord R hp sp l hi]

theorem penalty :
    2 * cos L * (C R p L - cos L) + (S R p L)^2 ≤
      2 * (pairInfo (cos L) - R.chi hp) := by
  nlinarith [sq_nonneg (C R p L - cos L),stability R hp sp l hi]

def insideMass (p : Fin (n+1) → ℝ) (L d : ℝ) :=
  ∑ i, if d ≤ place R i ∧ place R i ≤ L-d then p i else 0

theorem inside {d : ℝ} (a : 0 ≤ d) (b : d ≤ L/2) :
    insideMass R p L d * (cos (L-2*d)-cos L) ≤ C R p L - cos L := by
  have t (i : Fin (n+1)) (u : d ≤ place R i) (v : place R i ≤ L-d) :
      cos (L-2*d) ≤ cos (turn L (place R i)) := by
    rw [← Real.cos_abs (turn L (place R i))]
    have w : |turn L (place R i)| ≤ L-2*d := abs_le.mpr
      ⟨by unfold turn; linarith,by unfold turn; linarith⟩
    exact Real.antitoneOn_cos ⟨abs_nonneg _,by linarith [pi_pos]⟩
      ⟨by linarith,by linarith [pi_pos]⟩ w
  unfold insideMass C
  conv_rhs => rhs;rw [← one_mul (cos L),← sp,Finset.sum_mul]
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  apply sum_le_sum
  intro i _
  split
  next h =>
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [t i h.1 h.2]) (hp i).le
  next =>
    rw [zero_mul,sub_nonneg]
    exact mul_le_mul_of_nonneg_left (project hi (in_range R l i)) (hp i).le

theorem near_endpoints {d : ℝ} (a : 0 ≤ d) (b : d ≤ L/2) :
    (insideMass R p L d * (cos (L-2*d)-cos L))^2 + (S R p L)^2 ≤
      2 * (pairInfo (cos L) - R.chi hp) := by
  have h : 0 ≤ insideMass R p L d := by
    apply sum_nonneg
    intro i _
    split <;> first | exact (hp i).le | exact le_rfl
  have u := Real.antitoneOn_cos (show L-2*d ∈ Set.Icc (0:ℝ) π from
    ⟨by linarith,by linarith [pi_pos]⟩) ⟨nonneg R l,by linarith [pi_pos]⟩
      (show L-2*d ≤ L by linarith)
  have z := pow_le_pow_left₀ (mul_nonneg h (sub_nonneg.mpr u)) (inside R hp sp l hi a b) 2
  nlinarith [stability R hp sp l hi,
    mul_nonneg (cos_floor (nonneg R l) hi) (sub_nonneg.mpr (projected R hp sp l hi))]

end
end PathQubit
