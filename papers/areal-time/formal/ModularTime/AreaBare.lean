import ModularTime.AreaDynamics
import ModularTime.GowTimeLock

/-! Dropping the amplitude derivative restores the instantaneous threshold
even for arbitrarily many frequency iterations. -/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

variable {p s t z : ℝ}

def bare (n : ℕ) (z : ℝ) (i : ℕ) : Cov :=
  let r := iter n (tick i/z)
  if 0 < r then Cov.ref r 0 else Cov.ref 1 0

theorem bare_ground (n : ℕ) (z : ℝ) (i : ℕ) : (bare n z i).ground := by
  unfold bare
  dsimp only;split
  · exact Cov.ref_ground (by assumption) _
  · exact Cov.ref_ground one_pos _

theorem drop (n m : ℕ) (z : ℝ) (i : ℕ) :
    (bare n z i).loss (bare m z i) ≤
      (family (iter n) z i).loss (family (iter m) z i) := by
  have aux {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (b c : ℝ) :
      (Cov.ref r 0).loss (Cov.ref s 0) ≤ (Cov.ref r b).loss (Cov.ref s c) := by
    rw [Cov.ref_gap hr hs,Cov.ref_gap hr hs]
    exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (b-c)]) (by positivity)
  simp only [family,bare]
  split_ifs <;> apply aux <;> first | assumption | exact one_pos

theorem adjacent_bare (n : ℕ) (w : Waves) (hz : 0 < z)
    (hp : p+1 < ((2*order n:ℕ):ℝ)) :
    Cov.domain p (bare (n+1) z) (state w z) ↔ Cov.domain p (bare n z) (state w z) := by
  have hd : 0 < 2*order n := Nat.mul_pos (by decide) (order_pos n)
  have hc := sq_pos_of_ne_zero (coeff_nonzero n)
  have h := next_profile n hz
  have hsmall := ((h.small hd).eventually (gt_mem_nhds zero_lt_one)).mono
    (fun i a => (drop (n+1) n z i).trans a.le)
  apply (Cov.domains (bare_ground _ _) (bare_ground _ _)
    (fun i => physical (w i) hz) hsmall).1
  have hsum := (budget.leading hd (by positivity)
    (fun i => Cov.nonneg (family_ground _ _ i) (family_ground _ _ i).phys) h).mpr hp
  unfold Cov.domain budget at *
  apply Summable.of_norm_bounded hsum
  intro i
  have h0 := (rpow_pos_of_pos (tick_pos i) (-p)).le
  have hn := Cov.nonneg (bare_ground (n+1) z i) (bare_ground n z i).phys
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 hn)]
  exact mul_le_mul_of_nonneg_left (drop _ _ z i) h0

theorem bare_inst (n : ℕ) (w : Waves) (hz : 0 < z) (hp : p < 7) :
    Cov.domain p (bare (n+1) z) (state w z) ↔ budget p (fun i => (w i).excess z) := by
  induction n with
  | zero =>
    have he : (fun i => (bare 1 z i).loss (state w z i)) = fun i => (w i).excess z := by
      funext i
      have hr := rate_pos (tick i) z
      have h : iter 1 (tick i/z) = rate (tick i) z := first _
      simp [bare,h,if_pos hr,Cov.ref_loss hr,state,moment,Moments.excess,Moments.load]
    unfold Cov.domain;rw [he]
  | succ n ih =>
    have hl : p+1 < ((2*order (n+1):ℕ):ℝ) := by
      unfold order;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (adjacent_bare (n+1) w hz hl).trans ih

theorem bare_dynamics (n : ℕ) (w : Waves) (p : ℝ) (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    (p < 5 → (Cov.domain p (bare (n+1) s) (state w s) ↔
      Cov.domain p (bare (n+1) t) (state w t))) ∧
    (5 ≤ p → ¬(Cov.domain p (bare (n+1) s) (state w s) ∧
      Cov.domain p (bare (n+1) t) (state w t))) := by
  constructor
  · intro hp
    exact (bare_inst n w hs (by linarith : p < 7)).trans
      ((w.conserved_subfive hs ht hp).trans (bare_inst n w ht (by linarith)).symm)
  · rintro hp ⟨ha,hb⟩
    unfold Cov.domain at ha hb
    exact w.disjoint_five hs ht hne (le_refl 5)
      ⟨(bare_inst n w hs (by norm_num : (5:ℝ)<7)).mp (ha.lower hp),
        (bare_inst n w ht (by norm_num : (5:ℝ)<7)).mp (hb.lower hp)⟩

end ModularTime.Gowdy.WKB
