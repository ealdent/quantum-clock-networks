import GowdyCrossEnergy

/-! # Stability from the signed characteristic maximum principle

For an error system compare all four fields and their negatives. An
exponential weight absorbs the linear growth and a linear term absorbs an
additive source. The conclusion is local on a forward or backward cone.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Set Real
open scoped Interval
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

private abbrev Signed := Face × Bool

private def test (u : Bundle) (s K D σ : ℝ) (i : Signed) (p : ℝ × ℝ) :=
  exp ((-K*σ)*(p.1-s)) * (speed i.2 * u i.1 p) - σ*D*(p.1-s)

variable {u h : Bundle} {s t x K D B σ : ℝ} {i : Signed} {p : ℝ × ℝ}

private theorem test_cont (s K D σ : ℝ) {S : Set (ℝ × ℝ)}
    (hc : ∀ i, ContinuousOn (u i) S) (i : Signed) :
    ContinuousOn (test u s K D σ i) S :=
  ((Real.continuous_exp.comp (continuous_const.mul
    (continuous_fst.sub continuous_const))).continuousOn.mul
    (continuous_const.continuousOn.mul (hc i.1))).sub
    (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn

private theorem test_max
    (hm : ∀ j, test u s K D σ j p ≤ test u s K D σ i p) (j : Face) :
    |u j p| ≤ speed i.2 * u i.1 p := by
  have hd (a : Bool) : speed a * u j p ≤ speed i.2 * u i.1 p :=
    (mul_le_mul_iff_right₀ (exp_pos _)).mp ((sub_le_sub_iff_right _).mp (hm (j,a)))
  have hp : u j p ≤ speed i.2 * u i.1 p := by simpa [speed] using hd false
  have hn : -u j p ≤ speed i.2 * u i.1 p := by simpa [speed] using hd true
  exact abs_le.mpr ⟨by linarith,hp⟩

private theorem test_deriv (s K D σ : ℝ) {S : Set ℝ}
    (hd : HasDerivWithinAt (fun b => u i.1 (b,p.2+speed i.1.1*(b-p.1))) (h i.1 p) S p.1) :
    HasDerivWithinAt (fun b => test u s K D σ i (b,p.2+speed i.1.1*(b-p.1)))
      (exp ((-K*σ)*(p.1-s)) * (speed i.2 * h i.1 p - K*σ*(speed i.2*u i.1 p)) - σ*D) S p.1 := by
  have dt := (hasDerivAt_id' p.1).sub_const s
  refine (((dt.const_mul (-K*σ)).exp.hasDerivWithinAt.mul (hd.const_mul (speed i.2))).sub
    (dt.const_mul (σ*D)).hasDerivWithinAt).congr_deriv ?_
  simp only [sub_self,mul_zero,add_zero,Prod.mk.eta,mul_one]
  ring

private theorem test_sign {w z E : ℝ}
    (hσ : σ^2 = 1) (hs : 0 ≤ σ*(t-s)) (hD : 0 ≤ D)
    (hE : 0 < E) (hE' : E ≤ 1) (h : σ*z ≤ K*w + D) :
    (E * (z - K*σ*w) - σ*D) * (t-s) ≤ 0 := by
  have h₁ : E * (σ*z - K*w) ≤ D :=
    (mul_le_mul_of_nonneg_left (show σ*z - K*w ≤ D by linarith) hE.le).trans
      (mul_le_of_le_one_left hD hE')
  have he : (E * (z - K*σ*w) - σ*D) * (t-s) =
      (E * (σ*z - K*w) - D) * (σ*(t-s)) := by
    ring_nf
    rw [hσ]
    ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) hs

private theorem test_bound (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hσ : σ^2 = 1) (hs : ∀ y ∈ uIcc s t, 0 ≤ σ*(y-s))
    (hc : ∀ i, ContinuousOn (u i) (cone s t x))
    (hd : ∀ i p, p ∈ cone s t x →
      HasDerivWithinAt (fun b => u i (b,p.2+speed i.1*(b-p.1))) (h i p) (uIcc s t) p.1)
    (hb : ∀ i y, |y-x| ≤ |s-t| → |u i (s,y)| ≤ B)
    (hh : ∀ i p A, p ∈ cone s t x → (∀ j, |u j p| ≤ A) → |h i p| ≤ K*A + D)
    (a : Signed) : test u s K D σ a (t,x) ≤ B := by
  refine cone_max (fun i : Signed => i.1.1) (test_cont s K D σ hc) ?_ ?_ a
  · intro i p hp hm
    have hv := hh i.1 p _ hp (test_max hm)
    have hσ' : |σ| = 1 := by rw [← sqrt_sq_eq_abs,hσ,sqrt_one]
    have h₁ : σ*(speed i.2 * h i.1 p) ≤ K*(speed i.2 * u i.1 p) + D := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,hσ',abs_speed,one_mul,one_mul]
      exact hv
    have he : exp ((-K*σ)*(p.1-s)) ≤ 1 := by
      rw [exp_le_one_iff,neg_mul,neg_mul,mul_assoc]
      exact neg_nonpos.mpr (mul_nonneg hK (hs _ hp.1))
    exact ⟨_,test_sign hσ (hs t right_mem_uIcc) hD (exp_pos _) he h₁,
      test_deriv (i := i) s K D σ (hd i.1 p hp)⟩
  · intro i y hy
    simp only [test,sub_self,mul_zero,exp_zero,one_mul,sub_zero]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_speed,one_mul]
    exact hb i.1 y hy

theorem stability_cone (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : ∀ i, ContinuousOn (u i) (cone s t x))
    (hd : ∀ i p, p ∈ cone s t x →
      HasDerivWithinAt (fun b => u i (b,p.2+speed i.1*(b-p.1))) (h i p) (uIcc s t) p.1)
    (hb : ∀ i y, |y-x| ≤ |s-t| → |u i (s,y)| ≤ B)
    (hh : ∀ i p A, p ∈ cone s t x → (∀ j, |u j p| ≤ A) → |h i p| ≤ K*A + D)
    (i : Face) : |u i (t,x)| ≤ exp (K*|t-s|) * (B + D*|t-s|) := by
  let σ : ℝ := if s ≤ t then 1 else -1
  have hσ : σ^2 = 1 := by unfold σ; split <;> norm_num
  have hs (y) (hy : y ∈ uIcc s t) : σ*(y-s) = |y-s| := by
    rcases le_or_gt s t with h | h
    · rw [uIcc_of_le h] at hy
      simp only [σ,if_pos h,one_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    rw [uIcc_of_ge h.le] at hy
    simp only [σ,if_neg h.not_ge,neg_one_mul,abs_of_nonpos (sub_nonpos.mpr hy.2)]
  have hz (b : Bool) : speed b * u i (t,x) ≤ exp (K*|t-s|) * (B + D*|t-s|) := by
    have he := test_bound hK hD hσ (fun y hy => (abs_nonneg _).trans_eq (hs y hy).symm)
      hc hd hb hh (i,b)
    simp only [test] at he
    rw [neg_mul,neg_mul,mul_assoc,hs t right_mem_uIcc,
      mul_comm σ D,mul_assoc D,hs t right_mem_uIcc,exp_neg,sub_le_iff_le_add,inv_mul_le_iff₀ (exp_pos _)]
      at he
    exact he
  have hp := hz false
  have hn := hz true
  simp only [speed,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hp hn
  exact abs_le.mpr ⟨by linarith,hp⟩

#print axioms stability_cone
end ADM.Gowdy.Cross.Char
