import Toll
import Joint

/- Solutions of the constraint while new waves enter all the time. The distance to
   the trial solution stays below a bound that adds up the costs of the waves,
   and does not contain their number. -/
namespace Endless
open Filter Topology Complex Quiet Crowd Entry Ahead Matter Toll

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H : F →L[ℂ] F} {o N : ℕ} {g : ℝ → F}

/-- **A solution x of the constraint, with its rate y.** Between the entries of wave n
    and wave n+1 the constraint contains the first n+1 waves. The energies can be
    applied to x, and depend continuously on the size. The waves 0 to o are there at the
    start, in any state. A later wave is in its bell curve until it enters. A further
    disturbance r is allowed. -/
structure Solves (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (o N : ℕ) (x y r : ℝ → F) : Prop where
  cx : ContinuousOn x (Set.Ici (w.S 0))
  cy : ContinuousOn y (Set.Ici (w.S 0))
  ch : ∀ j < N, ContinuousOn (fun s => (h j ^ 2) (x s)) (Set.Ici (w.S 0))
  cp : ∀ j < N, ContinuousOn (fun s => (p j ^ 2) (x s)) (Set.Ici (w.S 0))
  enter : ∀ j < N, o < j → ∀ s ∈ Set.Icc (w.S 0) (w.S j), Bell (h j) (p j) (w.z j (w.S j)) (x s)
  dx : ∀ n < N, ∀ s ∈ Set.Ioo (w.S n) (w.S (n + 1)), HasDerivAt x (((w.pace s : ℝ) : ℂ) • y s) s
  dy : ∀ n < N, ∀ s ∈ Set.Ioo (w.S n) (w.S (n + 1)), HasDerivAt y (-(((w.pace s : ℝ) : ℂ) • (x s + full w h p H (n + 1) s (x s) + r s))) s

/-- The energy of a state, as a fraction of the background. -/
noncomputable def load (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (n : ℕ) (e : ℝ → F) (s : ℝ) : ℝ := (inner ℂ (e s) (full w h p H (n + 1) s (e s))).re

theorem s0_of {n : ℕ} {s : ℝ} (hs : w.S n ≤ s) : 0 < s := Sky.late hs

theorem coef_cont (f : ℝ → ℝ) (d : ∀ s, 0 < s → ∃ f', HasDerivAt f f' s) {n : ℕ} : ContinuousOn (fun s => ((f s : ℝ) : ℂ)) (Set.Icc (w.S n) (w.S (n + 1))) :=
  continuous_ofReal.comp_continuousOn fun s hs => by
    obtain ⟨f', hf⟩ := d s (s0_of hs.1)
    exact hf.continuousAt.continuousWithinAt

/-- The energies act continuously between two entries. -/
theorem full_cont {e : ℝ → F} (ce : ContinuousOn e (Set.Ici (w.S 0))) (ch : ∀ j < N, ContinuousOn (fun s => (h j ^ 2) (e s)) (Set.Ici (w.S 0)))
    (cp : ∀ j < N, ContinuousOn (fun s => (p j ^ 2) (e s)) (Set.Ici (w.S 0))) {n : ℕ} (hn : n < N) :
    ContinuousOn (fun s => full w h p H (n + 1) s (e s)) (Set.Icc (w.S n) (w.S (n + 1))) := by
  have sub : Set.Icc (w.S n) (w.S (n + 1)) ⊆ Set.Ici (w.S 0) := fun s hs => (w.mono (Nat.zero_le n)).trans hs.1
  have eq : (fun s => full w h p H (n + 1) s (e s)) = fun s => (∑ j ∈ Finset.range (n + 1), act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (e s)) + ((w.b₃ s : ℝ) : ℂ) • H (e s) := funext fun s => full_at _ _ _
  rw [eq]
  refine ContinuousOn.add (continuousOn_finset_sum _ fun j hj => ?_) ((coef_cont _ fun s hs => ⟨_, b₃_moves hs⟩).smul (H.continuous.comp_continuousOn (ce.mono sub)))
  have jn := Finset.mem_range.mp hj
  have c1 : ContinuousOn (fun s => ((w.b₁ s : ℝ) : ℂ)) (Set.Icc (w.S n) (w.S (n + 1))) := coef_cont _ fun s hs => ⟨_, b₁_moves hs⟩
  have c2 : ContinuousOn (fun s => ((w.β s j : ℝ) : ℂ)) (Set.Icc (w.S n) (w.S (n + 1))) := coef_cont (fun s => w.β s j) fun s hs => ⟨_, β_moves hs j⟩
  have c3 : ContinuousOn (fun s => ((w.part j s : ℝ) : ℂ)) (Set.Icc (w.S n) (w.S (n + 1))) :=
    continuous_ofReal.comp_continuousOn ((Sky.part_cont j).mono fun s hs => (w.mono (Nat.lt_succ_iff.mp jn)).trans hs.1)
  exact ((c1.smul ((cp j (lt_of_lt_of_le jn hn)).mono sub)).add (c2.smul ((ch j (lt_of_lt_of_le jn hn)).mono sub))).sub (c3.smul (ce.mono sub))

theorem self_re (x : F) : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- The energy of a state in terms of the motion and the shape of each wave. -/
theorem load_is (st : Stage h p H N) {n : ℕ} (hn : n < N) (e : ℝ → F) (s : ℝ) :
    load w h p H n e s = (∑ j ∈ Finset.range (n + 1), (w.b₁ s * ‖p j (e s)‖ ^ 2 + w.β s j * ‖h j (e s)‖ ^ 2 - w.part j s * ‖e s‖ ^ 2)) + w.b₃ s * (inner ℂ (e s) (H (e s))).re := by
  rw [load, full_at, inner_add_right, inner_sum, add_re, re_sum, inner_smul_right, re_ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl fun j hj => act_low (st.waves.one j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn)) _

theorem matter_abs (x : F) : |(inner ℂ x (H x)).re| ≤ ‖H‖ * ‖x‖ ^ 2 := by
  refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := mul_le_mul_of_nonneg_left (H.le_opNorm x) (norm_nonneg x)
  nlinarith

/-- The energy cannot be very negative, whatever the state of the waves is. -/
theorem load_low (st : Stage h p H N) {n : ℕ} (hn : n < N) (e : ℝ → F) {s : ℝ} (hs : w.S n ≤ s) (light : bars w n s + w.b₃ s * ‖H‖ ≤ 1 / 2) :
    -(1 / 2) * ‖e s‖ ^ 2 ≤ load w h p H n e s := by
  have s0 := s0_of hs
  have b := Sky.b_pos (w := w) s0
  rw [load_is st hn]
  have a : -(bars w n s * ‖e s‖ ^ 2) ≤ ∑ j ∈ Finset.range (n + 1), (w.b₁ s * ‖p j (e s)‖ ^ 2 + w.β s j * ‖h j (e s)‖ ^ 2 - w.part j s * ‖e s‖ ^ 2) := by
    rw [bars, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hs
    have := mul_le_mul_of_nonneg_right (Sky.part_le l) (sq_nonneg ‖e s‖)
    have := mul_nonneg b.1 (sq_nonneg ‖p j (e s)‖)
    have := mul_nonneg (Sky.β_pos (w := w) s0 j) (sq_nonneg ‖h j (e s)‖)
    simp only [bar]
    linarith
  have m := mul_le_mul_of_nonneg_left (abs_le.mp (matter_abs (H := H) (e s))).1 b.2.2
  have := mul_le_mul_of_nonneg_right light (sq_nonneg ‖e s‖)
  linarith

/-- **How the energy of an error changes.** -/
theorem load_moves (st : Stage h p H N) {n : ℕ} (hn : n < N) {e : ℝ → F} {v : F} {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) (d : HasDerivAt e v s)
    (ch : ∀ j < N, ContinuousAt (fun s => (h j ^ 2) (e s)) s) (cp : ∀ j < N, ContinuousAt (fun s => (p j ^ 2) (e s)) s) :
    HasDerivAt (load w h p H n e) (2 * (inner ℂ v (full w h p H (n + 1) s (e s))).re + (inner ℂ (e s) (drift w h p H (n + 1) s (e s))).re) s := by
  have s0 := s0_of hs.1.le
  have eq : load w h p H n e = fun s => (∑ j ∈ Finset.range (n + 1), (w.b₁ s * (inner ℂ (e s) ((p j ^ 2) (e s))).re + w.β s j * (inner ℂ (e s) ((h j ^ 2) (e s))).re - w.part j s * (inner ℂ (e s) (e s)).re)) + w.b₃ s * (inner ℂ (e s) (H (e s))).re := by
    funext t
    rw [load, full_at, inner_add_right, inner_sum, add_re, re_sum, inner_smul_right, re_ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [act_at, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, sub_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]; rfl
  rw [eq]
  have ce := d.continuousAt
  have eH := Runs.energy d (a := fun t => H (e t)) (H.continuous.continuousAt.comp ce) (Eventually.of_forall fun t => (st.sym _ _).symm)
  have e1 := Runs.energy d (a := e) ce (Eventually.of_forall fun t => rfl)
  have dj : ∀ j ∈ Finset.range (n + 1), HasDerivAt (fun s => w.b₁ s * (inner ℂ (e s) ((p j ^ 2) (e s))).re + w.β s j * (inner ℂ (e s) ((h j ^ 2) (e s))).re - w.part j s * (inner ℂ (e s) (e s)).re)
      (2 * (inner ℂ v (act (h j) (p j) (w.b₁ s) (w.β s j) (w.z j s) (e s))).re - (inner ℂ (e s) (act (h j) (p j) ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) (e s))).re) s := fun j hj => by
    have jn := Finset.mem_range.mp hj
    have W := st.waves.one j (lt_of_lt_of_le jn hn)
    have eh := Runs.energy d (a := fun t => (h j ^ 2) (e t)) (ch j (lt_of_lt_of_le jn hn)) (Eventually.of_forall fun t => (pow_sym W 2 _ _).symm)
    have ep := Runs.energy d (a := fun t => (p j ^ 2) (e t)) (cp j (lt_of_lt_of_le jn hn)) (Eventually.of_forall fun t => by
      simp only [pow_two, Module.End.mul_apply]; rw [W.p_sym, W.p_sym])
    refine ((((b₁_moves (w := w) s0).mul ep).add ((β_moves (w := w) s0 j).mul eh)).sub ((Sky.part_moves (inside hs (Nat.lt_succ_iff.mp jn))).mul e1)).congr_deriv ?_
    rw [act_at, act_at, show share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) = w.loss j s from rfl, show share (w.b₁ s) (w.β s j) (w.z j s) = w.part j s from rfl]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, sub_re, add_re, re_ofReal_mul]
    ring
  refine ((HasDerivAt.fun_sum dj).add ((b₃_moves (w := w) s0).mul eH)).congr_deriv ?_
  rw [full_at, drift_at]
  simp only [inner_add_right, inner_neg_right, inner_sum, inner_smul_right, add_re, neg_re, re_sum, re_ofReal_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The growth of the universe can raise the energy of an error only by what the
    means of the waves and the matter lose. -/
theorem drift_up (st : Stage h p H N) {n : ℕ} (hn : n < N) (x : F) {s : ℝ} (hs : w.S n ≤ s) :
    (inner ℂ x (drift w h p H (n + 1) s x)).re ≤ ((2 * w.q + 2) / s * bars w n s + 2 * w.q * w.b₃ s / s * ‖H‖) * ‖x‖ ^ 2 := by
  have s0 := s0_of hs
  have b := Sky.b_pos (w := w) s0
  have q0 := Sky.q0 (w := w)
  have γ := Sky.γ0 (w := w)
  have b0 := b.1
  have b3 := b.2.2
  rw [drift_at, inner_add_right, inner_neg_right, inner_sum, add_re, neg_re, re_sum, inner_smul_right, re_ofReal_mul, add_mul ((2 * w.q + 2) / s * bars w n s)]
  refine add_le_add ?_ ?_
  · rw [bars, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have jn := Finset.mem_range.mp hj
    have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp jn)).trans hs
    have β' := Sky.β_pos (w := w) s0 j
    rw [act_low (st.waves.one j (lt_of_lt_of_le jn hn))]
    have lo : share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) ≤ (2 * w.q + 2) / s * bar w j s :=
      (Sky.loss_bounds l).2.trans (by gcongr; exact Sky.part_le l)
    have := mul_le_mul_of_nonneg_right lo (sq_nonneg ‖x‖)
    have : 0 ≤ (2 * w.q + 2) * w.b₁ s / s * ‖p j x‖ ^ 2 := by positivity
    have : 0 ≤ (2 * w.q - w.r) * w.β s j / s * ‖h j x‖ ^ 2 := by positivity
    linarith
  · have m := mul_le_mul_of_nonneg_left (abs_le.mp (matter_abs (H := H) x)).1 (by positivity : 0 ≤ 2 * w.q * w.b₃ s / s)
    have e : -2 * w.q * w.b₃ s / s * (inner ℂ x (H x)).re = -(2 * w.q * w.b₃ s / s * (inner ℂ x (H x)).re) := by ring
    rw [e]; linarith

/-- The distance to the trial solution, with its rate and its energy. -/
noncomputable def gap (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (g x y : ℝ → F) (n : ℕ) (s : ℝ) : ℝ :=
  Stays.total (fun s => x s - wave w g s) (fun s => y s - rate w h p H g n s) (load w h p H n fun s => x s - wave w g s) s

/-- What the waves that have entered by the entry of wave n, and the matter, have used up. -/
noncomputable def used (w : Sky) (M A m : ℝ) (n : ℕ) (s : ℝ) : ℝ := (∑ j ∈ Finset.range (n + 1), (lose w j (w.S j) - lose w j s)) + (loseH w M A m (w.S 0) - loseH w M A m s)
noncomputable def cost (w : Sky) (M A m : ℝ) (n : ℕ) (s : ℝ) : ℝ := (∑ j ∈ Finset.range (n + 1), (err w j (w.S j) + 3 / 4 * w.first j - err w j s)) + (errH w M A m (w.S 0) - errH w M A m s)

theorem spin_cont : ContinuousOn (spin w) (Set.Ici (w.S 0)) := fun _ hs => (spin_moves (w := w) (Sky.late hs)).continuousAt.continuousWithinAt

theorem light_at {M : ℝ} (M0 : 0 ≤ M) (light : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * M ≤ 1 / 2) {n : ℕ} (hn : n < N) {s : ℝ} (hs : w.S n ≤ s) : bars w n s + w.b₃ s * M ≤ 1 / 2 := by
  have a : bars w n s ≤ ∑ j ∈ Finset.range N, w.first j := by
    refine (Finset.sum_le_sum fun j hj => bar_le ((w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hs)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => first_nonneg j
  have b : w.b₃ s ≤ w.b₃ (w.S 0) := by
    have := w.k0
    have q0 := Sky.q0 (w := w)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Sky.late le_rfl) ((w.mono (Nat.zero_le n)).trans hs) (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_right b M0
  linarith

variable {x y r : ℝ → F}

/-- **Between two entries** the distance grows by at most what is used up. -/
theorem between (st : Stage h p H N) (tr : Rest w h p H N g) (so : Solves w h p H o N x y r) {A m : ℝ} (A0 : 0 ≤ A) (m1 : 1 < m)
    (hr : ∀ s, w.S 0 ≤ s → w.pace s * ‖r s‖ ≤ A * s ^ (-m) * ‖x s‖) (light : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    {n : ℕ} (hn : n < N) {t : ℝ} (ht : t ∈ Set.Icc (w.S n) (w.S (n + 1))) :
    Real.sqrt (gap w h p H g x y n t) ≤ Real.exp ((∑ j ∈ Finset.range (n + 1), (lose w j (w.S n) - lose w j t)) + (loseH w ‖H‖ A m (w.S n) - loseH w ‖H‖ A m t)) *
      (Real.sqrt (gap w h p H g x y n (w.S n)) + ‖g (w.S 0)‖ * ((∑ j ∈ Finset.range (n + 1), (err w j (w.S n) - err w j t)) + (errH w ‖H‖ A m (w.S n) - errH w ‖H‖ A m t))) := by
  set G := ‖g (w.S 0)‖ with hG
  let e : ℝ → F := fun s => x s - wave w g s
  let v : ℝ → F := fun s => y s - rate w h p H g n s
  let L : ℝ → ℝ := fun s => -((∑ j ∈ Finset.range (n + 1), lose w j s) + loseH w ‖H‖ A m s)
  let R : ℝ → ℝ := fun s => -(G * ((∑ j ∈ Finset.range (n + 1), err w j s) + errH w ‖H‖ A m s))
  let ε₁ : ℝ → ℝ := fun s => A * s ^ (-m) / w.pace s
  let ε₂ : ℝ → ℝ := fun s => G * ((9 * w.pace s * bars₂ w n s + 3 / 2 * (w.q + 1) / s * bars w n s) + (1 / 2 * w.pace s * (w.b₃ s * ‖H‖) ^ 2 + w.q * w.b₃ s / s * ‖H‖ + A * s ^ (-m))) / w.pace s
  let ℓ : ℝ → ℝ := fun s => (2 * w.q + 2) / s * bars w n s + 2 * w.q * w.b₃ s / s * ‖H‖
  have q0 := Sky.q0 (w := w)
  have sub : Set.Icc (w.S n) t ⊆ Set.Icc (w.S n) (w.S (n + 1)) := Set.Icc_subset_Icc le_rfl ht.2
  have sub0 : Set.Icc (w.S n) t ⊆ Set.Ici (w.S 0) := fun s hs => (w.mono (Nat.zero_le n)).trans hs.1
  have io : ∀ {s}, s ∈ Set.Ioo (w.S n) t → s ∈ Set.Ioo (w.S n) (w.S (n + 1)) := fun hs => ⟨hs.1, hs.2.trans_le ht.2⟩
  have pos : ∀ {s}, s ∈ Set.Ioo (w.S n) t → 0 < s := fun hs => s0_of hs.1.le
  have cw : ContinuousOn (wave w g) (Set.Ici (w.S 0)) := spin_cont.smul tr.cont
  have cwh : ∀ j < N, ContinuousOn (fun s => (h j ^ 2) (wave w g s)) (Set.Ici (w.S 0)) := fun j hj => (spin_cont.smul (tr.conth j hj)).congr fun s _ => map_smul _ _ _
  have cwp : ∀ j < N, ContinuousOn (fun s => (p j ^ 2) (wave w g s)) (Set.Ici (w.S 0)) := fun j hj => (spin_cont.smul (tr.contp j hj)).congr fun s _ => map_smul _ _ _
  have ce : ContinuousOn e (Set.Ici (w.S 0)) := so.cx.sub cw
  have ceh : ∀ j < N, ContinuousOn (fun s => (h j ^ 2) (e s)) (Set.Ici (w.S 0)) := fun j hj => ((so.ch j hj).sub (cwh j hj)).congr fun s _ => map_sub _ _ _
  have cep : ∀ j < N, ContinuousOn (fun s => (p j ^ 2) (e s)) (Set.Ici (w.S 0)) := fun j hj => ((so.cp j hj).sub (cwp j hj)).congr fun s _ => map_sub _ _ _
  have cr : ContinuousOn (rate w h p H g n) (Set.Icc (w.S n) (w.S (n + 1))) :=
    (continuousOn_const.mul (spin_cont.mono fun s hs => (w.mono (Nat.zero_le n)).trans hs.1)).smul ((tr.cont.mono fun s hs => (w.mono (Nat.zero_le n)).trans hs.1).add ((full_cont tr.cont tr.conth tr.contp hn).const_smul (1 / 2 : ℂ)))
  have cN : ContinuousOn (load w h p H n e) (Set.Icc (w.S n) t) :=
    continuous_re.comp_continuousOn ((ce.mono sub0).inner ((full_cont ce ceh cep hn).mono sub))
  have dL : ∀ s, 0 < s → HasDerivAt L (2 * w.pace s * ε₁ s + ℓ s) s := fun s s0 => by
    refine ((HasDerivAt.fun_sum fun j _ => lose_moves (w := w) j s0).add (loseH_moves (w := w) (M := ‖H‖) (A := A) m1 s0)).neg.congr_deriv ?_
    have P := (pace_pos (w := w) s0).ne'
    simp only [ε₁, ℓ, bars, Finset.sum_neg_distrib, ← Finset.mul_sum]
    field_simp; ring
  have dR : ∀ s, 0 < s → HasDerivAt R (w.pace s * ε₂ s) s := fun s s0 => by
    refine (((HasDerivAt.fun_sum fun j _ => err_moves (w := w) j s0).add (errH_moves (w := w) (M := ‖H‖) (A := A) m1 s0)).const_mul G).neg.congr_deriv ?_
    have P := (pace_pos (w := w) s0).ne'
    simp only [ε₂, bars, bars₂, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp; ring
  have cL : ContinuousOn L (Set.Icc (w.S n) t) := fun s hs => (dL s (s0_of hs.1)).continuousAt.continuousWithinAt
  have cR : ContinuousOn R (Set.Icc (w.S n) t) := fun s hs => (dR s (s0_of hs.1)).continuousAt.continuousWithinAt
  have near : ∀ {s}, s ∈ Set.Ioo (w.S n) t → Set.Ici (w.S 0) ∈ 𝓝 s := fun {s} hs => Ici_mem_nhds ((w.mono (Nat.zero_le n)).trans_lt hs.1)
  have de : ∀ s ∈ Set.Ioo (w.S n) t, HasDerivAt e (((w.pace s : ℝ) : ℂ) • v s) s := fun s hs =>
    ((so.dx n hn s (io hs)).sub (wave_moves tr hn (io hs))).congr_deriv (by simp only [v]; rw [smul_sub])
  have main := Joint.stays_open (x := e) (y := v) (z := fun s => full w h p H (n + 1) s (e s)) (r := fun s => r s - miss w h p H g n s) (N := load w h p H n e) (ω := w.pace) (ε₁ := ε₁) (ε₂ := ε₂) (ℓ := ℓ) (L := L) (R := R)
    ht.1 (ce.mono sub0) ((so.cy.mono sub0).sub (cr.mono sub)) cN cL cR (fun s hs => (pace_pos (pos hs)).le) de
    (fun s hs => by
      refine ((so.dy n hn s (io hs)).sub (rate_moves tr hn (io hs))).congr_deriv ?_
      simp only [e, map_sub]; module)
    (fun s hs => load_moves st hn (io hs) (de s hs) (fun j hj => (ceh j hj).continuousAt (near hs)) (fun j hj => (cep j hj).continuousAt (near hs)))
    (fun s hs => by
      have := drift_up st hn (e s) (H := H) hs.1.le
      rw [inner_smul_left, conj_ofReal, re_ofReal_mul]
      simp only [ℓ]; linarith)
    (fun s hs => load_low st hn e hs.1.le (light_at (norm_nonneg H) light hn hs.1.le))
    (fun s hs => by
      have s0 := pos hs
      have P := pace_pos (w := w) s0
      have b1 := hr s (sub0 ⟨hs.1.le, hs.2.le⟩)
      have b2 := miss_le st tr hn hs.1.le
      have gs : ‖g s‖ = G := norm_same st tr s ⟨sub0 ⟨hs.1.le, hs.2.le⟩, (hs.2.le.trans ht.2).trans (w.mono hn)⟩
      have xs : ‖x s‖ ≤ ‖e s‖ + G := by
        have : x s = e s + wave w g s := by simp only [e, sub_add_cancel]
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [wave, norm_smul, spin_norm, one_mul, gs]
      have a0 : 0 ≤ A * s ^ (-m) := mul_nonneg A0 (Real.rpow_nonneg s0.le _)
      have b1' := b1.trans (mul_le_mul_of_nonneg_left xs a0)
      have eq : ε₁ s * ‖e s‖ + ε₂ s = (A * s ^ (-m) * ‖e s‖ + G * ((9 * w.pace s * bars₂ w n s + 3 / 2 * (w.q + 1) / s * bars w n s) + (1 / 2 * w.pace s * (w.b₃ s * ‖H‖) ^ 2 + w.q * w.b₃ s / s * ‖H‖ + A * s ^ (-m)))) / w.pace s := by
        simp only [ε₁, ε₂]; ring
      rw [eq, le_div_iff₀ P, mul_comm]
      rw [gs] at b2
      have := mul_le_mul_of_nonneg_left (norm_sub_le (r s) (miss w h p H g n s)) P.le
      linarith)
    (fun s hs => div_nonneg (mul_nonneg A0 (Real.rpow_nonneg (pos hs).le _)) (pace_pos (pos hs)).le)
    (fun s hs => by
      have s0 := pos hs
      have P := pace_pos (w := w) s0
      have b3 := (Sky.b_pos (w := w) s0).2.2
      have c1 : 0 ≤ bars w n s := Finset.sum_nonneg fun j _ => bar_nonneg s0
      have c2 : 0 ≤ bars₂ w n s := Finset.sum_nonneg fun j _ => sq_nonneg _
      have c3 := Real.rpow_nonneg s0.le (-m)
      have : 0 ≤ G := norm_nonneg _
      simp only [ε₂]; positivity)
    (fun s hs => by
      have s0 := pos hs
      have b3 := (Sky.b_pos (w := w) s0).2.2
      have c1 : 0 ≤ bars w n s := Finset.sum_nonneg fun j _ => bar_nonneg s0
      simp only [ℓ]; positivity)
    (fun s hs => dL s (pos hs)) (fun s hs => dR s (pos hs))
  refine main.trans (le_of_eq ?_)
  simp only [L, R, Finset.sum_sub_distrib]
  rw [show gap w h p H g x y n (w.S n) = Stays.total e v (load w h p H n e) (w.S n) from rfl]
  congr 2 <;> ring

/-- **When a wave enters**, the distance grows by at most 3/4 of its share. -/
theorem enters (st : Stage h p H N) (tr : Rest w h p H N g) (so : Solves w h p H o N x y r) (light : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    {n : ℕ} (on : o ≤ n) (hn : n + 1 < N) : Real.sqrt (gap w h p H g x y (n + 1) (w.S (n + 1))) ≤ Real.sqrt (gap w h p H g x y n (w.S (n + 1))) + ‖g (w.S 0)‖ * (3 / 4 * w.first (n + 1)) := by
  set s := w.S (n + 1) with hs
  have s0 : 0 < s := Sky.late le_rfl
  have S0 : w.S 0 ≤ s := w.mono (Nat.zero_le _)
  have W := st.waves.one (n + 1) hn
  have α0 := (Sky.b_pos (w := w) s0).1
  have β0 := Sky.β_pos (w := w) s0 (n + 1)
  have z0 := w.z0 (n + 1) s le_rfl
  have bg := tr.bell (n + 1) hn s S0
  set a := act (h (n + 1)) (p (n + 1)) (w.b₁ s) (w.β s (n + 1)) (w.z (n + 1) s) with ha
  have f : ∀ x, full w h p H (n + 1 + 1) s x = full w h p H (n + 1) s x + a x := fun x => by
    rw [full_at, full_at, Finset.sum_range_succ, ← ha]; abel
  have b : Bell (h (n + 1)) (p (n + 1)) (w.z (n + 1) s) (x s - wave w g s) := by
    have b1 := so.enter (n + 1) hn (Nat.lt_succ_of_le on) s ⟨S0, le_rfl⟩
    have b2 := bg.smul (spin w s)
    rw [Bell] at b1 b2 ⊢
    rw [map_sub, map_sub, wave, b1, b2, smul_sub]
  have same : load w h p H (n + 1) (fun s => x s - wave w g s) s = load w h p H n (fun s => x s - wave w g s) s := by
    simp only [load]
    rw [f, inner_add_right, add_re, ha, act_is W z0 b, inner_smul_right, off_mean W z0 b b, mul_zero, zero_re, add_zero]
  have dr : y s - rate w h p H g (n + 1) s = (y s - rate w h p H g n s) + (I * spin w s * (1 / 2)) • a (g s) := by
    rw [rate, rate, f]; module
  have d : ‖(I * spin w s * (1 / 2)) • a (g s)‖ ≤ ‖g (w.S 0)‖ * (3 / 4 * w.first (n + 1)) := by
    have A := act_norm W α0 β0 z0 bg
    have s2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have f0 := first_nonneg (w := w) (n + 1)
    rw [norm_same st tr s ⟨S0, w.mono hn.le⟩] at A
    rw [norm_smul, norm_mul, norm_mul, norm_I, spin_norm, one_mul, one_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    calc 1 / 2 * ‖a (g s)‖ ≤ 1 / 2 * (Real.sqrt 2 * w.first (n + 1) * ‖g (w.S 0)‖) := by gcongr; exact A
      _ ≤ 1 / 2 * (3 / 2 * w.first (n + 1) * ‖g (w.S 0)‖) := by gcongr
      _ = _ := by ring
  have low := load_low st (Nat.lt_of_succ_lt hn) (fun s => x s - wave w g s) (w.mono n.le_succ) (light_at (norm_nonneg H) light (Nat.lt_of_succ_lt hn) (w.mono n.le_succ))
  have j := Joint.jump (x := x s - wave w g s) (y := y s - rate w h p H g n s) (d := (I * spin w s * (1 / 2)) • a (g s)) low
  simp only [gap, Stays.total]
  rw [same, dr]
  exact j.trans (add_le_add le_rfl d)

/-- **A solution stays near the trial solution, however many waves enter.** The
    bound adds up a cost for each wave that has entered. -/
theorem stays (st : Stage h p H N) (tr : Rest w h p H N g) (so : Solves w h p H o N x y r) (ho : w.S o = w.S 0) {A m : ℝ} (A0 : 0 ≤ A) (m1 : 1 < m)
    (hr : ∀ s, w.S 0 ≤ s → w.pace s * ‖r s‖ ≤ A * s ^ (-m) * ‖x s‖) (light : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2) :
    ∀ n, o ≤ n → n < N → ∀ t ∈ Set.Icc (w.S n) (w.S (n + 1)), Real.sqrt (gap w h p H g x y n t) ≤ Real.exp (used w ‖H‖ A m n t) * (Real.sqrt (gap w h p H g x y o (w.S 0)) + ‖g (w.S 0)‖ * cost w ‖H‖ A m n t) := by
  intro n on
  induction n, on using Nat.le_induction with
  | base =>
    intro hn t ht
    have b := between st tr so A0 m1 hr light hn ht
    have same : ∀ j ∈ Finset.range (o + 1), w.S j = w.S o := fun j hj =>
      le_antisymm (w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (ho.le.trans (w.mono (Nat.zero_le j)))
    have e1 : ∑ j ∈ Finset.range (o + 1), (lose w j (w.S j) - lose w j t) = ∑ j ∈ Finset.range (o + 1), (lose w j (w.S o) - lose w j t) :=
      Finset.sum_congr rfl fun j hj => by rw [same j hj]
    have e2 : ∑ j ∈ Finset.range (o + 1), (err w j (w.S o) - err w j t) ≤ ∑ j ∈ Finset.range (o + 1), (err w j (w.S j) + 3 / 4 * w.first j - err w j t) :=
      Finset.sum_le_sum fun j hj => by rw [same j hj]; linarith [first_nonneg (w := w) j]
    rw [used, cost, e1]
    rw [ho] at b e2 ⊢
    refine b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add e2 le_rfl) (norm_nonneg _))) (Real.exp_pos _).le)
  | succ n on ih =>
    intro hn t ht
    have i := ih (Nat.lt_of_succ_lt hn) (w.S (n + 1)) ⟨w.mono n.le_succ, le_rfl⟩
    have b := between st tr so A0 m1 hr light hn ht
    have c := enters st tr so light on hn
    set a := w.S (n + 1) with ha
    have a0 : 0 < a := Sky.late le_rfl
    have t0 : 0 < t := s0_of ht.1
    set G := ‖g (w.S 0)‖ with hG
    have G0 : 0 ≤ G := norm_nonneg _
    -- the reserves only shrink
    have mono : ∀ f : ℝ → ℝ, (∀ s, 0 < s → ∃ f', HasDerivAt f f' s ∧ f' ≤ 0) → ∀ u v, 0 < u → u ≤ v → f v ≤ f u := fun f hf u v hu huv => by
      have : AntitoneOn f (Set.Icc u v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u v) (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
        · obtain ⟨f', d, -⟩ := hf s (hu.trans_le hs.1); exact d.continuousAt.continuousWithinAt
        · obtain ⟨f', d, -⟩ := hf s (hu.trans_le (interior_subset hs).1); exact d.differentiableAt.differentiableWithinAt
        · obtain ⟨f', d, l⟩ := hf s (hu.trans_le (interior_subset hs).1); rwa [d.deriv]
      exact this ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    have q0 := Sky.q0 (w := w)
    have H0 := norm_nonneg H
    have e1 : ∀ j, ∀ u v, 0 < u → u ≤ v → err w j v ≤ err w j u := fun j => mono _ fun s s0 => ⟨_, err_moves j s0, by
      have := pace_pos (w := w) s0; have := bar_nonneg (w := w) (j := j) s0
      exact neg_nonpos.mpr (by positivity)⟩
    have e2 : ∀ u v, 0 < u → u ≤ v → errH w ‖H‖ A m v ≤ errH w ‖H‖ A m u := mono _ fun s s0 => ⟨_, errH_moves m1 s0, by
      have := pace_pos (w := w) s0; have := (Sky.b_pos (w := w) s0).2.2; have := Real.rpow_nonneg s0.le (-m)
      exact neg_nonpos.mpr (by positivity)⟩
    have l1 : ∀ j, ∀ u v, 0 < u → u ≤ v → lose w j v ≤ lose w j u := fun j => mono _ fun s s0 => ⟨_, lose_moves j s0, by
      have := bar_nonneg (w := w) (j := j) s0
      exact neg_nonpos.mpr (by positivity)⟩
    have l2 : ∀ u v, 0 < u → u ≤ v → loseH w ‖H‖ A m v ≤ loseH w ‖H‖ A m u := mono _ fun s s0 => ⟨_, loseH_moves m1 s0, by
      have := (Sky.b_pos (w := w) s0).2.2; have := Real.rpow_nonneg s0.le (-m)
      exact neg_nonpos.mpr (by positivity)⟩
    have Sa : ∀ j ∈ Finset.range (n + 1), w.S j ≤ a := fun j hj => w.mono ((Finset.mem_range.mp hj).le)
    have u0 : 0 ≤ used w ‖H‖ A m n a := add_nonneg (Finset.sum_nonneg fun j hj => sub_nonneg.mpr (l1 j _ _ (Sky.late le_rfl) (Sa j hj))) (sub_nonneg.mpr (l2 _ _ (Sky.late le_rfl) (w.mono (Nat.zero_le _))))
    have ex : 1 ≤ Real.exp (used w ‖H‖ A m n a) := Real.one_le_exp u0
    set D := (∑ j ∈ Finset.range (n + 1 + 1), (err w j a - err w j t)) + (errH w ‖H‖ A m a - errH w ‖H‖ A m t) with hD
    have D0 : 0 ≤ D := add_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (e1 j _ _ a0 ht.1)) (sub_nonneg.mpr (e2 _ _ a0 ht.1))
    have f0 := first_nonneg (w := w) (n + 1)
    have u1 : used w ‖H‖ A m (n + 1) t = ((∑ j ∈ Finset.range (n + 1 + 1), (lose w j a - lose w j t)) + (loseH w ‖H‖ A m a - loseH w ‖H‖ A m t)) + used w ‖H‖ A m n a := by
      simp only [used, Finset.sum_range_succ _ (n + 1), Finset.sum_sub_distrib, ← ha]; ring
    have c1 : cost w ‖H‖ A m (n + 1) t = cost w ‖H‖ A m n a + 3 / 4 * w.first (n + 1) + D := by
      simp only [cost, hD, Finset.sum_range_succ _ (n + 1), Finset.sum_sub_distrib, Finset.sum_add_distrib, ← ha]; ring
    rw [u1, c1, Real.exp_add, mul_assoc]
    refine b.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    set Q := Real.sqrt (gap w h p H g x y o (w.S 0)) + G * cost w ‖H‖ A m n a with hQ
    have k1 : G * (3 / 4 * w.first (n + 1)) + G * D ≤ Real.exp (used w ‖H‖ A m n a) * (G * (3 / 4 * w.first (n + 1)) + G * D) := le_mul_of_one_le_left (by positivity) ex
    calc _ ≤ Real.exp (used w ‖H‖ A m n a) * Q + G * (3 / 4 * w.first (n + 1)) + G * D := by linarith
      _ ≤ Real.exp (used w ‖H‖ A m n a) * Q + Real.exp (used w ‖H‖ A m n a) * (G * (3 / 4 * w.first (n + 1)) + G * D) := by linarith
      _ = _ := by rw [hQ]; ring

#print axioms load_low
#print axioms load_moves
#print axioms drift_up
#print axioms between
#print axioms enters
#print axioms stays
end Endless
