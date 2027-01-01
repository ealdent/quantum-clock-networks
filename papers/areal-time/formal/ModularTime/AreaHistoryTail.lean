import ModularTime.AreaHistoryCenter

/-! Control of each conditional energy under a common orbit. The
multiplicative constant for a high band can approach one, independently
of the distribution on marks and the smallest positive mark mass. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Finset Real Cov
set_option maxHeartbeats 1000000
variable {T I : Type*} [Fintype T] [Fintype I] {p : T → ℝ} {A : T → Cov}
variable {u d : ℝ}

theorem center_near (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : ∀ a, (A a).ground) (B : Cov) (hb : B.ground)
    (hD : ∀ a, (A a).loss B ≤ d) : B.loss (center p A) ≤ d := by
  have hu : ∑ a, p a*(A a).loss B ≤ d :=
    (sum_le_sum (s:=univ) (fun a _ => mul_le_mul_of_nonneg_left (hD a) (hp a))).trans_eq
      (by rw [← sum_mul,hs,one_mul])
  rw [decompose hp hs hA,base] at hu
  rw [loss,Cov.symm,← loss]
  linarith only [hu,mass_ge hp hs hA,mul_le_mul_of_nonneg_right (mass_ge hp hs hA)
    (Cov.nonneg (center_ground hp hs hA) hb.phys)]

theorem compare {B C V : Cov} (hb : B.ground) (hc : C.ground) (hv : V.phys)
    (hu : 0 < u) (h : (1+u)*B.loss C < u^2) :
    B.loss V ≤ (1+u)*C.loss V + (2*(1+u)/u)*B.loss C := by
  let D := B.loss C
  have hD : 0 ≤ D := Cov.nonneg hb hc.phys
  let S := Cov.combine (-1) (1+u) B C
  have hd : S.det = u^2-(1+u)*D := by
    rw [show S = Cov.combine (-1) (1+u) B C from rfl,Cov.combine_det hb hc]
    unfold D
    ring
  have hs : 0 < S.det := hd.symm ▸ sub_pos.mpr h
  have he (W : Cov) : S.form W = (1+u)*C.form W - B.form W := by
    dsimp [S,Cov.combine,form]
    ring
  have hf : 0 < S.form C := by
    rw [he,Cov.self hc]
    have hh : D < u := lt_of_mul_lt_mul_left
      (show (1+u)*D < (1+u)*u by linarith only [h,hu]) (by positivity)
    unfold D loss at hh
    linarith
  have hp : 0 < S.P := by
    have ht := trace_identity S C
    rw [hc.2] at ht
    have hp := hc.1
    apply pos_of_mul_pos_left _ (mul_pos hp hf).le
    rw [← mul_assoc,ht]
    positivity
  let b := (1+u)*D/u
  have hb' : 0 ≤ b := by unfold b; positivity
  have he' : b*u = (1+u)*D := div_mul_cancel₀ _ hu.ne'
  have hb'' : b ≤ u := (div_le_iff₀ hu).mpr (by linarith only [h])
  have hq : (u-b)^2 ≤ S.det := by
    rw [hd]
    linarith only [he',mul_le_mul_of_nonneg_left hb'' hb']
  have ht := trace_bound hp hq hv
  rw [he] at ht
  have h2 : 2*(1+u)/u*B.loss C = 2*b := by unfold b D; ring
  rw [h2]
  unfold loss
  linarith

def cost (w : I → ℝ) (B V : I → Cov) := ∑ i, w i * (B i).loss (V i)

theorem band_compare {B C V : I → Cov} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, (B i).ground) (hc : ∀ i, (C i).ground) (hv : ∀ i, (V i).phys)
    (hu : 0 < u) (h : ∀ i, (1+u)*(B i).loss (C i) < u^2) :
    cost w B V ≤ (1+u)*cost w C V + (2*(1+u)/u)*cost w B C := by
  unfold cost
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (compare (hb i) (hc i) (hv i) hu (h i))
    (hw i)).trans_eq (by ring)

theorem reserve (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (A : I → T → Cov) (hA : ∀ i a, (A i a).ground) (w : I → ℝ)
    (V : I → Cov) :
    ∑ a, p a*cost w (fun i => A i a) V =
      (∑ i, w i*base p (A i)) + cost (fun i => w i*mass p (A i))
        (fun i => center p (A i)) V := by
  unfold cost
  simp only [mul_sum]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = w i * ∑ a, p a*(A i a).loss (V i) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [decompose hp hs (hA i)]; ring

end ModularTime.Gowdy.History
