import ModularTime.AreaSampler
import ModularTime.AreaCutoff
import ModularTime.AreaCharge

/-! Schedule bounds when the field is a single joint state and some
preparations can carry almost the entire occupation allowance. Only the
random addresses are sampled independently. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real Draws Meter
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] {m b : ℕ} {n h c d w₀ v u : ι → ℝ}
  {E : ℝ} {e : Panel m ι}

theorem slot_square (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (v : ι → ℝ) (y : Panel m ι)
    (hy : ∀ j, (y j)^2 ≤ 1) (t : ℝ) :
    (∑ σ : Schedule m b ι, prob n σ*(score v y σ-t)^2) ≤
      (full (fun i => n i*v i) y - t)^2 + ∑ i, n i*(v i)^2 := by
  have hh := centered (pick_one n ((m:ℝ)*b)) (draw v y (b:=b)) t
  rw [average_slot hm hb] at hh
  refine hh.trans (add_le_add_left (le_trans ?_
    (variance_slot hm hb hn v (fun _ => 1) (fun _ => Or.inr rfl))) _)
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro a _
  cases a with
  | none => simp [draw]
  | some i =>
    simp only [pick,draw,mul_one,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg _) (hy _))
      (div_nonneg (hn.1.1 i) (mul_pos hm hb).le)

theorem quadratic (hm : 0 < (m:ℝ)) (hu : ∀ i, 0 < u i)
    (hE : ∀ i, u i*d i = E) (he : ∀ j, 0 ≤ e j)
    (hs : ∑ j, u j.2*e j ≤ m*E) (w₀ : ι → ℝ) :
    (full w₀ (fun j => defect (e j)))^2 ≤ ∑ i, d i*(w₀ i)^2 := by
  have hx : ∑ j, u j.2*defect (e j)^2 ≤ m*E := by
    refine le_trans (sum_le_sum ?_) hs
    intro j _
    rw [defect,Real.sq_sqrt (le_min zero_le_one (he j))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hu _).le
  apply le_trans (weighted_Cauchy (fun j : Fin m × ι => w₀ j.2/m)
    (fun j => defect (e j)) (fun j => hu j.2))
  apply le_trans (mul_le_mul_of_nonneg_left hx
    (sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hu j.2).le))
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_sum,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  have hi := hu i
  rw [← hE i]
  field_simp

theorem linear (hm : 0 < (m:ℝ)) (hu : ∀ i, 0 < u i)
    (hE : ∀ i, u i*d i = E) (hp : 0 ≤ E) (he : ∀ j, 0 ≤ e j)
    (hs : ∑ j, u j.2*e j ≤ m*E) (hw : ∀ i, d i*w₀ i ≤ 1) :
    full w₀ e ≤ 1 := by
  rcases hp.eq_or_lt with h|h
  · have hz : ∑ j, u j.2*e j = 0 :=
      le_antisymm (by simpa [← h] using hs)
        (sum_nonneg fun j _ => mul_nonneg (hu _).le (he _))
    have ht (j : Fin m × ι) : e j = 0 := by
      have eq := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hu j.2).le
        (he j))).mp hz j (mem_univ _)
      exact (mul_eq_zero.mp eq).resolve_left (hu _).ne'
    simp [full,ht]
  apply le_of_mul_le_mul_left _ (mul_pos hm h)
  rw [mul_one,full,mul_sum]
  refine le_trans (sum_le_sum ?_) hs
  intro j _
  rw [← mul_assoc,show m*E*(w₀ j.2 / m) = u j.2*(d j.2*w₀ j.2) by
    rw [← hE j.2]; field_simp]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hu _).le (hw _)) (he j)

theorem shared (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (hh : ∀ i, 1 ≤ h i)
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 < u i)
    (hE : ∀ i, u i*d i = E) (hp : 0 ≤ E) (he : ∀ j, 0 ≤ e j)
    (hs : ∑ j, u j.2*e j ≤ m*E) :
    (∑ σ : Schedule m b ι, prob n σ*score (q h d c n) e σ) ≤ 1 ∧
    (∑ σ : Schedule m b ι, prob n σ*(score (q h d c n)
      (fun j => defect (e j)) σ)^2) ≤ signal h d c n := by
  have hh' (i : ι) := zero_lt_one.trans_le (hh i)
  constructor
  · have eq := first (pick_one n ((m:ℝ)*b)) (draw (q h d c n) e (b:=b))
    rw [average_slot hm hb] at eq
    apply le_trans eq.le
    apply linear hm hu hE hp he hs
    intro i
    change d i*w h d c n i ≤ 1
    have hq : 0 ≤ q h d c n i :=
      div_nonneg (hc i).1 (add_nonneg (hh' i).le (mul_nonneg (hd i) (hn.1.1 i)))
    linarith only [part hh' hd hn c i,(hc i).2,mul_nonneg (hh' i).le hq]
  · have hx := slot_square hm hb hn (q h d c n) (fun j => defect (e j))
      (fun j => defect_sq (he j)) 0
    simp only [sub_zero] at hx
    apply le_trans hx
    rw [← identity hh' hd hn c]
    refine add_le_add (quadratic hm hu hE he hs (w h d c n)) ?_
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (hn.1.1 i) (hh i)) (sq_nonneg _))

end ModularTime.Gowdy.Design.Charge
