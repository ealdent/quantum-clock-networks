import GowdySingleNear

/-! # The local Jacobian stays strictly signed on either side of zero delay

The mixed endpoint response is the polarized energy of the two fundamental
solutions. Its derivative follows from the same exact monotonicity identity
as the delay, now polarized.
-/
noncomputable section
namespace ADM.Gowdy.Single.Near
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set

theorem jac_energy {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    jac (s,t) (s,t) =
      (UV.energy (launch (freq 0) s 1 1) t - UV.energy (launch (freq 0) s 1 0) t -
        UV.energy (launch (freq 0) s 0 1) t)/2 := by
  obtain ⟨hy,hv⟩ := scaled_transfer (freq_pos 0) hs ht 1 1
  unfold UV.energy
  rw [hy,hv]
  simp only [jac,a,b,c,d,μ,trans_eq 0 (show Positive (s,t) from ⟨hs,ht⟩),Step.top,Step.bot,scaled]
  ring

theorem jac_deriv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun u => jac (s,u) (s,u))
      (-(a (s,t)*b (s,t))/(2*freq 0^2*t^3)) t := by
  have hk := freq_pos 0
  have H (p q : ℝ) := energy_deriv (launch (freq 0) s p q) hk ht
  have g := (((H 1 1).sub (H 1 0)).sub (H 0 1)).div_const 2
  have e :
      (-(a (s,t)*b (s,t))/(2*freq 0^2*t^3)) =
        ((-(y (launch (freq 0) s 1 1) t^2/(2*freq 0^2*t^3))) -
         (-(y (launch (freq 0) s 1 0) t^2/(2*freq 0^2*t^3))) -
         (-(y (launch (freq 0) s 0 1) t^2/(2*freq 0^2*t^3))))/2 := by
    rw [(scaled_transfer hk hs ht 1 1).1]
    simp only [a,b,trans_eq 0 (show Positive (s,t) from ⟨hs,ht⟩),Step.top,scaled]
    ring
  rw [e]
  exact g.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun _ hu => jac_energy hs hu)

namespace Box
variable (B : Box)

theorem jac_neg {x : Pair} (hx : x ∈ B.region) (hn : x.1 ≠ x.2) : jac x x < 0 := by
  let s := x.1
  let Δ := x.2 - s
  let t := fun r : ℝ => s + r*Δ
  let F := fun r => jac (s,t r) (s,t r)
  let G := fun r => -(a (s,t r)*b (s,t r))/(2*freq 0^2*t r^3)*Δ
  have hs : 0 < s := (B.pos x hx).1
  have hmem (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : (s,t r) ∈ B.region := by
    have ht : (s,s) ∈ B.region := ⟨hx.1,hx.1⟩
    have he := B.convex.add_smul_sub_mem ht hx hr
    change (s+r*(s-s),s+r*Δ) ∈ B.region at he
    simpa only [sub_self,mul_zero,add_zero] using he
  have hder (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt F (G r) r := by
    have h : HasDerivAt t Δ r := by simpa only [one_mul] using
      (((hasDerivAt_id' r).mul_const Δ).const_add s)
    exact (jac_deriv hs (B.pos _ (hmem r hr)).2).comp r h
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  have hm := hmem r (Ioo_subset_Icc_self hr)
  have ht : 0 < t r := (B.pos _ hm).2
  have ha := (B.regular _ hm).2.1
  obtain ⟨L,hL,hb⟩ := B.b_factor hm
  have hg : G r < 0 := by
    have hΔ : 0 < Δ^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn.symm)
    have hk := freq_pos 0
    have hh : 0 < a (s,t r) * L * r * Δ^2 / (2*freq 0^2*t r^3) :=
      div_pos (mul_pos (mul_pos (mul_pos ha hL) hr.1) hΔ) (by positivity)
    have ht' : t r - s = r*Δ := by unfold t; ring
    unfold G
    rw [hb]
    change -(a (s,t r)*(L*(t r - s)))/(2*freq 0^2*t r^3)*Δ < 0
    rw [ht']
    exact (show _ = -(a (s,t r)*L*r*Δ^2/(2*freq 0^2*t r^3)) by ring).trans_lt
      (neg_neg_of_pos hh)
  have h0 : F 0 = 0 := by
    simp only [F,t,zero_mul,add_zero,jac,(initial hs).2.1,(initial hs).2.2.1,
      mul_zero]
  have h1 : F 1 = jac x x := by simp [F,t,Δ,s]
  rw [h1,h0,sub_zero,sub_zero,div_one] at he
  exact he ▸ hg

end Box

#print axioms jac_deriv
#print axioms Box.jac_neg

end ADM.Gowdy.Single.Near
