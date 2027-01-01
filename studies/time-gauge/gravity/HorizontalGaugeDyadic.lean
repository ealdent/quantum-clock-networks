import HorizontalGaugeDecode

/-! # Control at the critical half derivative

The shell weights in the note are the H^(r+1/2) energies. A dyadic
Parseval bound makes each such perturbation negligible, including
the borderline power and with no stochastic independence. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

def distanceWeight (n m : ℕ) : ℝ := ((1:ℝ)/2)^(m-n+(n-m))

private def head (n m : ℕ) : ℝ :=
  if n ≤ m then ((1:ℝ)/2)^(m-n) else 3 - 2 * ((1:ℝ)/2)^(n-m)

private theorem bounds (n m : ℕ) : 0 ≤ head n m ∧ head n m ≤ 3 := by
  have hp (j : ℕ) : ((1:ℝ)/2)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold head
  split
  · exact ⟨by positivity,(hp _).trans (by norm_num)⟩
  exact ⟨by linarith [hp (n-m)], sub_le_self _ (by positivity)⟩

private theorem step (n m : ℕ) : head (n+1) m - head n m = distanceWeight n m := by
  unfold head distanceWeight
  rcases lt_trichotomy n m with h|h|h
  · rw [if_pos (by omega),if_pos h.le,Nat.sub_eq_zero_of_le h.le,add_zero,
      show m-n=m-(n+1)+1 by omega,pow_succ]
    ring
  · subst m
    simp
    norm_num
  rw [if_neg (by omega),if_neg h.not_ge,Nat.sub_eq_zero_of_le h.le,zero_add,
    show n+1-m=n-m+1 by omega,pow_succ]
  ring

theorem dyadic {e w : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hp : ∀ n, 0 ≤ w n)
    (hs : Summable w)
    (hb : ∀ n, e n ≤ ∑' m, distanceWeight n m * w m) : Summable e := by
  let E (n : ℕ) := ∑' m, head n m * w m
  have ht (n : ℕ) : Summable (fun m => head n m * w m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (bounds n m).1 (hp m))
      (fun m => mul_le_mul_of_nonneg_right (bounds n m).2 (hp m)) (hs.mul_left 3)
  have hl (n : ℕ) : e n ≤ E (n+1) - E n := by
    refine (hb n).trans_eq ?_
    unfold E
    rw [← (ht (n+1)).tsum_sub (ht n)]
    exact tsum_congr (fun m => by rw [← sub_mul,step])
  apply summable_of_sum_range_le (c:= (∑' m, 3 * w m) - E 0) he
  intro n
  refine (Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hl i)).trans ?_
  rw [Finset.sum_range_sub]
  exact sub_le_sub_right ((ht n).tsum_le_tsum
    (fun m => mul_le_mul_of_nonneg_right (bounds n m).2 (hp m)) (hs.mul_left 3)) _

/-- For periodic fields choose ρ with positive summable cell weights,
constant on each period cube, and uniform within each cube. -/
theorem smooth_of_bands {r : ℕ} {G : V → ℝ} {ρ : Measure V} (hr : volume ≪ ρ)
    (hm : ∀ n, Measurable fun z : V × V => tape r G n z.1 z.2)
    (hi : ∀ n v, Integrable (fun x => tape r G n x v ^ 2) ρ)
    (he : ∀ v, ∃ w : ℕ → ℝ, (∀ m, 0 ≤ w m) ∧ Summable w ∧
      ∀ n, (∫ x, tape r G n x v ^ 2 ∂ρ) ≤ ∑' m, distanceWeight n m * w m) :
    SmoothError r G := by
  have hv (v : V) : ∀ᵐ x ∂(volume : Measure V),
      Tendsto (fun n => tape r G n x v) atTop (𝓝 0) := by
    obtain ⟨w,hp,hs,hb⟩ := he v
    apply hr.ae_le
    exact vanish (Z:=fun n x => tape r G n x v)
      (fun n => (hm n).comp (measurable_id.prodMk measurable_const)) (fun n => hi n v)
      (dyadic (fun n => integral_nonneg fun _ => sq_nonneg _) hp hs hb)
  let S := {z : V × V | Tendsto (fun n => tape r G n z.1 z.2) atTop (𝓝 0)}
  have hs : MeasurableSet S := measurableSet_tendsto _ hm
  exact (Measure.ae_ae_comm (p:=fun x v => Tendsto (fun n => tape r G n x v) atTop (𝓝 0))
    (μ:=(volume : Measure V)) (ν:=(volume : Measure V)) hs).mpr (Eventually.of_forall hv)

#print axioms dyadic
#print axioms smooth_of_bands
end Tail
end ADM.MovingGauge.Horizontal
