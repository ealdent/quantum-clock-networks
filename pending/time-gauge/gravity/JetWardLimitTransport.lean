import JetWardLimitControl

/-! # Moving the vanishing seed chains across a word -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {d k : ℕ} {P : OpNet E}

theorem move (A : Scheme E) (us xs ys : List R) (f z : R) :
    raw A us * chain A xs z * raw A (f::ys) =
      raw A (us++[f]) * chain A xs z * raw A ys -
        raw A us * chain A (f::xs) z * raw A ys := by
  simp only [raw_append,raw,mul_one,chain_cons,comm,sub_mul,mul_sub,mul_assoc]
  abel

theorem prefix_fades (hf : Fades (state A P)) (hp : Degree A k P) (us : List R)
    (hc : WordCap A (us.length+us.length+k)) : Fades (state A (raw A us*P)) := by
  have hb : Capped (state A (raw A us.reverse * raw A us * P)) :=
    (((Degree.word us.reverse).mul (Degree.word us)).mul hp).cap
      (by simpa only [List.length_reverse] using hc)
  apply Fades.of_sq
  apply (hb.inner_zero (show Tendsto _ _ _ from hf)).congr'
  filter_upwards with n
  simp only [state,Pi.mul_apply,Module.End.mul_apply]
  rw [raw_adj A us n,real_inner_comm]

theorem Vanishing.extend (hv : Vanishing A d)
    (hc : ∀ j, 2 ≤ j → j ≤ 2*d+2 → WordCap A j)
    (us xs ys : List R) (z : R) (hx : 1 ≤ xs.length)
    (hd : us.length+xs.length+ys.length ≤ d+1) :
    Fades (state A (raw A us * chain A xs z * raw A ys)) := by
  induction ys generalizing us xs with
  | nil =>
    rw [raw,mul_one]
    exact prefix_fades (hv xs hx (by omega) z) (chain_degree A xs z) us
      (hc _ (by omega) (by omega))
  | cons f ys ih =>
    rw [move]
    rw [List.length_cons] at hd
    have h₁ := ih (us++[f]) xs hx (by simp; omega)
    have h₂ := ih us (f::xs) (by simp) (by simp; omega)
    exact h₁.sub h₂

/-- The norm of the HH error on an arbitrary fixed word through depth d
goes to zero. Only caps through 2d+2 and the stated seed limits enter. -/
theorem Vanishing.strong (hv : Vanishing A d)
    (hc : ∀ j, 2 ≤ j → j ≤ 2*d+2 → WordCap A j) (f g : R) (ys : List R)
    (hy : ys.length ≤ d) :
    Fades fun n => (A n).bracket f g ((A n).word ys) := by
  have h := hv.extend hc [] [f] ys g (by simp) (by simp; omega)
  rw [raw,one_mul] at h
  have eq : (fun n => (A n).bracket f g ((A n).word ys)) =
      state A (chain A [f] g * raw A ys) := by
    funext n
    rw [← raw_seed]
    rfl
  rw [eq]
  exact h

/-- A weaker transfer. No high moment of the transported chain is needed
if only a fixed matrix element is required. -/
theorem Vanishing.matrix (hv : Vanishing A d)
    (us xs ys : List R) (z : R) (hx : 1 ≤ xs.length)
    (hd : xs.length+ys.length ≤ d+1)
    (hc : ∀ j, us.length ≤ j → j ≤ us.length+ys.length → WordCap A j) :
    Tendsto (fun n => ⟪(A n).word us,chain A xs z n ((A n).word ys)⟫_ℝ)
      atTop (𝓝 0) := by
  induction ys generalizing us xs with
  | nil =>
    have hb := hc us.length le_rfl (by simp) us rfl
    apply (hb.inner_zero (show Tendsto _ _ _ from hv xs hx (by omega) z)).congr'
    filter_upwards with n
    exact real_inner_comm _ _
  | cons f ys ih =>
    rw [List.length_cons] at hd hc
    have h₁ := ih (f::us) xs hx (by omega) (fun j hj hk => hc j
      (by rw [List.length_cons] at hj; omega) (by rw [List.length_cons] at hk; omega))
    have h₂ := ih us (f::xs) (by simp) (by rw [List.length_cons]; omega)
      (fun j hj hk => hc j hj (by omega))
    have ht := h₁.sub h₂
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards with n
    simp only [chain_cons,comm,Pi.sub_apply,LinearMap.sub_apply,Pi.mul_apply,
      Module.End.mul_apply,normal,inner_sub_right,Stage.word,Stage.symm]
    abel

theorem Vanishing.weak (hv : Vanishing A d) (f g : R) (us ys : List R) (hy : ys.length ≤ d)
    (hc : ∀ j, us.length ≤ j → j ≤ us.length+ys.length → WordCap A j) :
    Tendsto (fun n => ⟪(A n).word us,(A n).bracket f g ((A n).word ys)⟫_ℝ)
      atTop (𝓝 0) :=
  hv.matrix us [f] ys g (by simp) (by simp; omega) hc

#print axioms Vanishing.strong
#print axioms Vanishing.weak
end ADM.Quantum.JetWard.Regulated
