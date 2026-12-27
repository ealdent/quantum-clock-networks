import Ahead

/- The matter in the trial solution: its state changes with one time, which does
   not depend on the waves, on their number or on their states. -/
namespace Matter
open Filter Topology Complex Quiet Crowd Entry Ahead

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H : F →L[ℂ] F} {N : ℕ} {g : ℝ → F}

/-- What does not change between the entries does not change at all. -/
theorem steady {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ℕ → ℝ} (mono : Monotone S) {f : ℝ → E} (c : ContinuousOn f (Set.Ici (S 0))) (N : ℕ)
    (d : ∀ n < N, ∀ s ∈ Set.Ioo (S n) (S (n + 1)), HasDerivAt f 0 s) : ∀ s ∈ Set.Icc (S 0) (S N), f s = f (S 0) := by
  have one : ∀ n < N, ∀ s ∈ Set.Icc (S n) (S (n + 1)), f s = f (S n) := fun n hn s hs => by
    rcases hs.1.eq_or_lt with e | lt
    · rw [← e]
    have ab : S n < S (n + 1) := lt.trans_le hs.2
    have cc : ContinuousOn f (closure (Set.Ioo (S n) (S (n + 1)))) := by
      rw [closure_Ioo ab.ne]; exact c.mono fun t ht => (mono (Nat.zero_le n)).trans ht.1
    have m : (S n + S (n + 1)) / 2 ∈ Set.Ioo (S n) (S (n + 1)) := ⟨by linarith, by linarith⟩
    have k : Set.EqOn f (fun _ => f ((S n + S (n + 1)) / 2)) (Set.Ioo (S n) (S (n + 1))) := fun u hu => by
      have := (convex_Ioo (S n) (S (n + 1))).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ => 0) (C := 0) (fun t ht => (d n hn t ht).hasDerivWithinAt) (fun _ _ => by simp) m hu
      rw [zero_mul] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have k' := k.of_subset_closure (cc.mono subset_rfl) continuousOn_const subset_closure subset_rfl
    rw [closure_Ioo ab.ne] at k'
    rw [k' hs, k' ⟨le_rfl, ab.le⟩]
  have at' : ∀ n ≤ N, f (S n) = f (S 0) := fun n hn => by
    induction n with
    | zero => rfl
    | succ n ih => rw [one n hn _ ⟨mono n.le_succ, le_rfl⟩, ih (Nat.le_of_succ_le hn)]
  intro s hs
  clear c
  induction N with
  | zero => rw [le_antisymm hs.2 hs.1]
  | succ n ih =>
    rcases le_total s (S n) with l | l
    · exact ih (fun m hm => d m (hm.trans n.lt_succ_self)) (fun m hm => one m (hm.trans n.lt_succ_self)) (fun m hm => at' m (hm.trans n.le_succ)) ⟨hs.1, l⟩
    · rw [one n n.lt_succ_self s ⟨l, hs.2⟩, at' n n.le_succ]

/-- A quantity A of the matter alone. -/
def Of (h p : ℕ → Module.End ℂ F) (N : ℕ) (A : F →L[ℂ] F) : Prop := ∀ j < N, Commute (A : F →ₗ[ℂ] F) (h j) ∧ Commute (A : F →ₗ[ℂ] F) (p j)

theorem of_all {A : F →L[ℂ] F} (hA : Of h p N A) {n : ℕ} (hn : n ≤ N) (α : ℝ) (β : ℕ → ℝ) (z : ℕ → ℂ) (x : F) : all h p α β z n (A x) = A (all h p α β z n x) := by
  have : Commute (A : F →ₗ[ℂ] F) (all h p α β z n) := Commute.sum_right _ _ _ fun j hj => by
    obtain ⟨a, b⟩ := hA j ((Finset.mem_range.mp hj).trans_le hn)
    unfold piece act
    exact (((b.pow_right 2).smul_right _).add_right ((a.pow_right 2).smul_right _)).sub_right ((Commute.one_right _).smul_right _)
  exact (LinearMap.congr_fun this.eq x).symm

/-- **How the mean value of a quantity of the matter changes.** The waves drop out. -/
theorem mean_moves (st : Stage h p H N) (tr : Rest w h p H N g) {A : F →L[ℂ] F} (hA : Of h p N A) {n : ℕ} (hn : n < N) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) :
    HasDerivAt (fun s => inner ℂ (g s) (A (g s))) (I * ((w.pace s * w.b₃ s / 2 : ℝ) : ℂ) * (inner ℂ (g s) (H (A (g s))) - inner ℂ (g s) (A (H (g s))))) s := by
  have d := tr.moves n hn s hs
  have dA := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s d
  refine (d.inner ℂ dA).congr_deriv ?_
  set K := full w h p H (n + 1) s with hK
  have e1 : (A.restrictScalars ℝ) (-(I * ((w.pace s / 2 : ℝ) : ℂ)) • K (g s)) = -(I * ((w.pace s / 2 : ℝ) : ℂ)) • A (K (g s)) := map_smul A _ _
  have e2 : (A.restrictScalars ℝ) (g s) = A (g s) := rfl
  have sy : inner ℂ (K (g s)) (A (g s)) = inner ℂ (g s) (K (A (g s))) := full_sym st hn s _ _
  have k1 : K (A (g s)) = A (all h p (w.b₁ s) (w.β s) (fun j => w.z j s) (n + 1) (g s)) + ((w.b₃ s : ℝ) : ℂ) • H (A (g s)) := by
    rw [hK, full, LinearMap.add_apply, of_all hA hn]; rfl
  have k2 : A (K (g s)) = A (all h p (w.b₁ s) (w.β s) (fun j => w.z j s) (n + 1) (g s)) + ((w.b₃ s : ℝ) : ℂ) • A (H (g s)) := by
    rw [hK, full, LinearMap.add_apply, map_add]
    exact congrArg _ (map_smul A _ _)
  simp only [Function.comp]
  rw [e1, e2, inner_smul_left, inner_smul_right, sy, k1, k2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [map_neg, map_mul, conj_I, conj_ofReal]
  push_cast
  ring

/-- The one time. -/
noncomputable def time (w : Sky) (s : ℝ) : ℝ := if w.q = 1 then Real.log s / (2 * w.k) else s ^ (1 - w.q) / (2 * w.k * (1 - w.q))

theorem time_moves {s : ℝ} (s0 : 0 < s) : HasDerivAt (time w) (w.pace s * w.b₃ s / 2) s := by
  have k0 := w.k0
  have v : w.pace s * w.b₃ s / 2 = s ^ (-w.q) / (2 * w.k) := by
    rw [Sky.pace, Sky.b₃, show w.k * s ^ w.q * (1 / w.k ^ 2 * s ^ (-2 * w.q)) / 2 = (s ^ w.q * s ^ (-2 * w.q)) / (2 * w.k) by field_simp, ← Real.rpow_add s0]
    ring_nf
  rw [v]
  by_cases h1 : w.q = 1
  · have e : time w = fun s => Real.log s / (2 * w.k) := by funext s; rw [time, if_pos h1]
    rw [e, h1, Real.rpow_neg s0.le, Real.rpow_one]
    exact (Real.hasDerivAt_log s0.ne').div_const _
  · have e : time w = fun s => s ^ (1 - w.q) / (2 * w.k * (1 - w.q)) := by funext s; rw [time, if_neg h1]
    have ne : 1 - w.q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [e]
    refine ((Exact.power (1 - w.q) s0).div_const _).congr_deriv ?_
    rw [show 1 - w.q - 1 = -w.q by ring]; field_simp

theorem mean_cont (tr : Rest w h p H N g) (A : F →L[ℂ] F) : ContinuousOn (fun s => inner ℂ (g s) (A (g s))) (Set.Ici (w.S 0)) :=
  tr.cont.inner (A.continuous.comp_continuousOn tr.cont)

/-- **One time for the matter, however many waves there are and however many are
    still to come.** A quantity C that changes the energy of the matter by ν turns
    with exp(iντ(s)). Every quantity of a system with finitely many levels is a
    sum of such ones. -/
theorem turns (st : Stage h p H N) (tr : Rest w h p H N g) {C : F →L[ℂ] F} (hC : Of h p N C) {ν : ℝ} (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x) :
    ∀ s ∈ Set.Icc (w.S 0) (w.S N), inner ℂ (g s) (C (g s)) = exp (I * ν * ((time w s - time w (w.S 0) : ℝ) : ℂ)) * inner ℂ (g (w.S 0)) (C (g (w.S 0))) := by
  have S0 : 0 < w.S 0 := Sky.late le_rfl
  let f : ℝ → ℂ := fun s => exp (-(I * ν * ((time w s : ℝ) : ℂ))) * inner ℂ (g s) (C (g s))
  have ct : ContinuousOn (time w) (Set.Ici (w.S 0)) := fun s hs => (time_moves (w := w) (S0.trans_le hs)).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Set.Ici (w.S 0)) :=
    (continuous_exp.comp_continuousOn (continuousOn_const.mul (continuous_ofReal.comp_continuousOn ct)).neg).mul (mean_cont tr C)
  have k := steady w.mono cf N fun n hn s hs => by
    have s0 : 0 < s := Sky.late (inside hs le_rfl).le
    have dt := ((lift (time_moves (w := w) s0)).const_mul (I * ν)).neg.cexp
    refine (dt.mul (mean_moves st tr hC hn hs)).congr_deriv ?_
    have : inner ℂ (g s) (H (C (g s))) - inner ℂ (g s) (C (H (g s))) = ν * inner ℂ (g s) (C (g s)) := by rw [← inner_sub_right, e, inner_smul_right]
    rw [this]
    simp only [Pi.neg_apply]
    ring
  intro s hs
  have k' := k s hs
  simp only [f] at k'
  have u : exp (I * ν * ((time w s : ℝ) : ℂ)) * exp (-(I * ν * ((time w s : ℝ) : ℂ))) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc inner ℂ (g s) (C (g s)) = exp (I * ν * ((time w s : ℝ) : ℂ)) * (exp (-(I * ν * ((time w s : ℝ) : ℂ))) * inner ℂ (g s) (C (g s))) := by rw [← mul_assoc, u, one_mul]
    _ = _ := by rw [k', ← mul_assoc, ← exp_add]; congr 2; push_cast; ring

/-- The trial solution keeps its norm. -/
theorem norm_same (st : Stage h p H N) (tr : Rest w h p H N g) : ∀ s ∈ Set.Icc (w.S 0) (w.S N), ‖g s‖ = ‖g (w.S 0)‖ := fun s hs => by
  have t := turns st tr (C := ContinuousLinearMap.id ℂ F) (ν := 0) (fun j _ => ⟨Commute.one_left _, Commute.one_left _⟩) (fun x => by simp) s hs
  simp only [ContinuousLinearMap.id_apply, ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul] at t
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at t
  have : ‖g s‖ ^ 2 = ‖g (w.S 0)‖ ^ 2 := by exact_mod_cast t
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

#print axioms steady
#print axioms mean_moves
#print axioms turns
#print axioms norm_same
end Matter
