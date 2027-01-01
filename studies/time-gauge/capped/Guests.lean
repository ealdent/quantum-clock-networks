import Excited
import Carries
import Rooted
import Radix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/- Waves of any kind that come in for ever. A wave may have two levels, any finite number of levels, or
   infinitely many. The energy of one wave has a limit, and this limit may differ from wave to wave. -/
namespace Guests
open Filter Topology Complex Bracket Comoving Excited ContinuousLinearMap

/-- The state has a growing part, which is `true`, and a shrinking part. Its time runs backwards. -/
def way : Bool → ℝ
  | true => 1
  | false => -1

theorem way_abs (σ : Bool) : |way σ| = 1 := by cases σ <;> simp [way]
theorem way_sq (σ : Bool) : way σ * way σ = 1 := by cases σ <;> simp [way]

/-- **The waves and the matter.** H is the energy of the matter and k the pace of the expansion. Wave j
    comes in at the size S j, and up to the size s not more than `count s` waves have come in. The operator w j is the
    energy of the wave relative to the background, without its mean in the quiet state, w' j is its
    rate of change, c j is a bound for its size, and T j s is the sum of c j over all sizes from s on. The projection q σ j asks if the wave has left its quiet state in
    the part σ. -/
structure Host (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  k : ℝ
  r : ℝ
  ε : ℝ
  α : ℝ
  β : ℝ
  η : ℝ
  κ : ℝ
  s₀ : ℝ
  H : F →L[ℂ] F
  S : ℕ → ℝ
  count : ℝ → ℕ
  q : Bool → ℕ → ℝ → F →L[ℂ] F
  w : ℕ → ℝ → F →L[ℂ] F
  w' : ℕ → ℝ → F →L[ℂ] F
  c : ℕ → ℝ → ℝ
  T : ℕ → ℝ → ℝ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Host
variable (W : Host F)

/-- The energy of all waves. -/
noncomputable def K (s : ℝ) : F →L[ℂ] F := ∑ j ∈ Finset.range (W.count s), W.w j s
noncomputable def K' (s : ℝ) : F →L[ℂ] F := ∑ j ∈ Finset.range (W.count s), W.w' j s
/-- The energy of the waves together with that of the matter. -/
noncomputable def Q (s : ℝ) : F →L[ℂ] F := W.K s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H
noncomputable def Q' (s : ℝ) : F →L[ℂ] F := W.K' s + ((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ) • W.H
/-- The rate at which the part σ turns. -/
noncomputable def pace (σ : Bool) (s : ℝ) : ℝ := way σ * (W.k * s)

/-- **What is assumed.** The first group says what a wave is: its quiet state moves with Schrödinger's
    equation, it does nothing to other waves or to the matter, and it is absent until it comes in. The second group
    has the sizes: what one wave does over all later sizes (`gather`), what it does at one size (`turn`), and
    three sums over the waves that have come in. -/
structure Holds [CompleteSpace F] : Prop where
  s0 : 0 < W.s₀
  k0 : 0 < W.k
  r0 : 0 < W.r
  along : ∀ σ j, Along (W.q σ j) W.Q (W.pace σ) W.s₀
  asks : ∀ σ j s, W.s₀ ≤ s → Asks (W.q σ j s)
  centred : ∀ σ j s, W.s₀ ≤ s → Centred (W.q σ j s) (W.w j s)
  selfH : star W.H = W.H
  selfw : ∀ j s, W.s₀ ≤ s → star (W.w j s) = W.w j s
  Hq : ∀ σ j s, W.s₀ ≤ s → Commute W.H (W.q σ j s)
  Hw : ∀ j s, W.s₀ ≤ s → Commute W.H (W.w j s)
  ww : ∀ i j, i ≠ j → ∀ s t, W.s₀ ≤ s → W.s₀ ≤ t → Commute (W.w i s) (W.w j t)
  qw : ∀ σ i j, i ≠ j → ∀ s t, W.s₀ ≤ s → W.s₀ ≤ t → Commute (W.q σ i s) (W.w j t)
  qq : ∀ σ i j, i ≠ j → ∀ s, W.s₀ ≤ s → Commute (W.q σ i s) (W.q σ j s)
  rate : ∀ j s, W.s₀ ≤ s → HasDerivWithinAt (W.w j) (W.w' j s) (Set.Ici W.s₀) s
  late : ∀ j s, W.s₀ ≤ s → s < W.S j → W.w j s = 0
  from_start : ∀ j, W.s₀ ≤ W.S j
  arrive : ∀ j s, W.s₀ ≤ s → W.count s ≤ j → s < W.S j
  more : ∀ s t, W.s₀ ≤ s → s ≤ t → W.count s ≤ W.count t
  size : ∀ j s, W.s₀ ≤ s → ‖W.w j s‖ ≤ W.c j s
  size' : ∀ j s, W.s₀ ≤ s → ‖W.w' j s‖ ≤ W.r / s * W.c j s
  tail : ∀ j s, W.s₀ ≤ s → HasDerivWithinAt (W.T j) (-W.c j s) (Set.Ici W.s₀) s
  tail0 : ∀ j s, W.s₀ ≤ s → 0 ≤ W.T j s
  dies : ∀ j, Tendsto (W.T j) atTop (𝓝 0)
  gather : ∀ j s, W.S j ≤ s → W.T j s ≤ W.η / W.S j
  turn : ∀ j s, W.s₀ ≤ s → s * W.c j s ≤ W.κ
  sum₁ : ∀ s, W.s₀ ≤ s → ∑ j ∈ Finset.range (W.count s), W.c j s / W.S j ≤ W.α / s
  sum₂ : ∀ s, W.s₀ ≤ s → ∑ j ∈ Finset.range (W.count s), W.c j s ^ 2 ≤ (W.β / s) ^ 2
  sum₃ : ∀ s, W.s₀ ≤ s → ∑ j ∈ Finset.range (W.count s), W.c j s ≤ W.ε
  β0 : 0 ≤ W.β
  small : W.ε + 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ ≤ 1 / 2
end Host

omit [InnerProductSpace ℂ F] in
/-- What commutes at every size commutes with the rate of change. -/
theorem commute_rate [NormedSpace ℂ F] {f : ℝ → F →L[ℂ] F} {f' T : F →L[ℂ] F} {s₀ s : ℝ} (hs : s₀ ≤ s) (d : HasDerivWithinAt f f' (Set.Ici s₀) s) (c : ∀ t, s₀ ≤ t → Commute (f t) T) : Commute f' T := by
  have h1 := (d.mul_const T).sub (d.const_mul T)
  have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : F →L[ℂ] F)) (f' * T - T * f') (Set.Ici s₀) s :=
    h1.congr (fun t ht => (sub_eq_zero.mpr (c t ht)).symm) (sub_eq_zero.mpr (c s hs)).symm
  exact sub_eq_zero.mp ((uniqueDiffOn_Ici s₀ s hs).eq_deriv _ h2 (hasDerivWithinAt_const _ _ _))

/-- **The mean in the quiet state stays taken out.** -/
theorem centred_rate {q w Q : ℝ → F →L[ℂ] F} {w' : F →L[ℂ] F} {ω : ℝ → ℝ} {s₀ s : ℝ} (hs : s₀ ≤ s) (a : Along q Q ω s₀) (hc : ∀ t, s₀ ≤ t → Centred (q t) (w t))
    (d : HasDerivWithinAt w w' (Set.Ici s₀) s) (b : br (q s) (Q s) = br (q s) (w s)) : Centred (q s) w' := by
  have dq := a.rate s hs
  rw [b] at dq
  have dp := dq.const_sub 1
  have h1 := (dp.mul d).mul dp
  have h2 := h1.congr (f₁ := fun _ => (0 : F →L[ℂ] F)) (fun t ht => (hc t ht).symm) (hc s hs).symm
  have h3 := (uniqueDiffOn_Ici s₀ s hs).eq_deriv _ h2 (hasDerivWithinAt_const s (Set.Ici s₀) (0 : F →L[ℂ] F))
  have z := hc s hs
  unfold Centred at z ⊢
  simp only [Pi.mul_apply] at h3
  set z₀ : ℂ := I * ω s / 2 with hz
  have e : (-(z₀ • br (q s) (w s)) * w s + (1 - q s) * w') * (1 - q s) + (1 - q s) * w s * -(z₀ • br (q s) (w s)) = (1 - q s) * w' * (1 - q s) := by
    have e1 : br (q s) (w s) = -((1 - q s) * w s - w s * (1 - q s)) := by unfold br; noncomm_ring
    have e2 : br (q s) (w s) * w s * (1 - q s) + (1 - q s) * w s * br (q s) (w s) = 0 := by
      rw [e1]
      calc _ = w s * ((1 - q s) * w s * (1 - q s)) - ((1 - q s) * w s * (1 - q s)) * w s := by noncomm_ring
        _ = 0 := by rw [z]; simp
    have e3 : (-(z₀ • br (q s) (w s)) * w s + (1 - q s) * w') * (1 - q s) + (1 - q s) * w s * -(z₀ • br (q s) (w s)) = (1 - q s) * w' * (1 - q s) - z₀ • (br (q s) (w s) * w s * (1 - q s) + (1 - q s) * w s * br (q s) (w s)) := by
      simp only [add_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add]; abel
    rw [e3, e2, smul_zero, sub_zero]
  rw [← e]; exact h3

variable [CompleteSpace F]

namespace Host.Holds
variable {W : Host F} (h : W.Holds)
include h

theorem pos {s : ℝ} (hs : W.s₀ ≤ s) : 0 < s := h.s0.trans_le hs
theorem Spos (j : ℕ) : 0 < W.S j := h.s0.trans_le (h.from_start j)
theorem c0 (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : 0 ≤ W.c j s := (norm_nonneg _).trans (h.size j s hs)
theorem ε0 : 0 ≤ W.ε := (Finset.sum_nonneg fun j _ => h.c0 j le_rfl).trans (h.sum₃ W.s₀ le_rfl)
theorem η0 : 0 ≤ W.η := by
  have := mul_nonneg ((h.tail0 0 _ (h.from_start 0)).trans (h.gather 0 _ le_rfl)) (h.Spos 0).le
  rwa [div_mul_cancel₀ _ (h.Spos 0).ne'] at this
theorem κ0 : 0 ≤ W.κ := (mul_nonneg h.s0.le (h.c0 0 le_rfl)).trans (h.turn 0 _ le_rfl)
theorem α0 : 0 ≤ W.α := by
  have := (Finset.sum_nonneg fun j _ => div_nonneg (h.c0 j le_rfl) (h.Spos j).le).trans (h.sum₁ W.s₀ le_rfl)
  have := mul_nonneg this h.s0.le
  rwa [div_mul_cancel₀ _ h.s0.ne'] at this

/-- A wave has no energy until it comes in, and its energy starts to grow without a jump. -/
theorem gone {j : ℕ} {s : ℝ} (hs : W.s₀ ≤ s) (l : s ≤ W.S j) (b : W.s₀ < W.S j) : W.w j s = 0 ∧ W.w' j s = 0 := by
  have zero : ∀ t ∈ Set.Icc W.s₀ (W.S j), W.w j t = 0 := fun t ht => by
    rcases ht.2.lt_or_eq with l | e
    · exact h.late j t ht.1 l
    · have c : Tendsto (W.w j) (𝓝[Set.Ico W.s₀ t] t) (𝓝 (W.w j t)) := (h.rate j t ht.1).continuousWithinAt.mono Set.Ico_subset_Ici_self
      have z : Tendsto (W.w j) (𝓝[Set.Ico W.s₀ t] t) (𝓝 0) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (h.late j u hu.1 (e ▸ hu.2)).symm)
      have ne : (𝓝[Set.Ico W.s₀ t] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by rw [e]; exact b.ne)]; exact ⟨ht.1, le_rfl⟩
      exact tendsto_nhds_unique c z
  refine ⟨zero s ⟨hs, l⟩, ?_⟩
  have d := ((h.rate j s hs).mono Set.Icc_subset_Ici_self).congr (f₁ := fun _ => (0 : F →L[ℂ] F)) (fun t ht => (zero t ht).symm) (zero s ⟨hs, l⟩).symm
  exact (uniqueDiffOn_Icc b s ⟨hs, l⟩).eq_deriv _ d (hasDerivWithinAt_const _ _ _)

theorem away {j : ℕ} {s : ℝ} (hs : W.s₀ ≤ s) (l : s < W.S j) : W.w j s = 0 ∧ W.w' j s = 0 := h.gone hs l.le (hs.trans_lt l)

theorem K_is {s : ℝ} (hs : W.s₀ ≤ s) {m : ℕ} (hm : W.count s ≤ m) : W.K s = ∑ j ∈ Finset.range m, W.w j s ∧ W.K' s = ∑ j ∈ Finset.range m, W.w' j s :=
  ⟨Finset.sum_subset (Finset.range_subset_range.mpr hm) fun j _ hj => (h.away hs (h.arrive j s hs (not_lt.mp fun x => hj (Finset.mem_range.mpr x)))).1,
   Finset.sum_subset (Finset.range_subset_range.mpr hm) fun j _ hj => (h.away hs (h.arrive j s hs (not_lt.mp fun x => hj (Finset.mem_range.mpr x)))).2⟩

theorem Hw' (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : Commute W.H (W.w' j s) := (commute_rate hs (h.rate j s hs) fun t ht => (h.Hw j t ht).symm).symm
theorem qw' (σ : Bool) {i j : ℕ} (ne : i ≠ j) {s : ℝ} (hs : W.s₀ ≤ s) : Commute (W.q σ i s) (W.w' j s) :=
  (commute_rate hs (h.rate j s hs) fun t ht => (h.qw σ i j ne s t hs ht).symm).symm
theorem ww' {i j : ℕ} (ne : i ≠ j) {s : ℝ} (hs : W.s₀ ≤ s) : Commute (W.w' i s) (W.w' j s) := by
  have h1 : ∀ t, W.s₀ ≤ t → Commute (W.w j t) (W.w' i s) := fun t ht => (commute_rate hs (h.rate i s hs) fun u hu => h.ww i j ne u t hu ht).symm
  exact (commute_rate hs (h.rate j s hs) h1).symm

theorem selfw' (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : star (W.w' j s) = W.w' j s := by
  have h2 : HasDerivWithinAt (fun s => star (W.w j s)) (star (W.w' j s)) (Set.Ici W.s₀) s :=
    ((starL' ℝ : (F →L[ℂ] F) ≃L[ℝ] (F →L[ℂ] F)).toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt s (h.rate j s hs)
  have h3 := h2.congr (f₁ := W.w j) (fun t ht => (h.selfw j t ht).symm) (h.selfw j s hs).symm
  exact (uniqueDiffOn_Ici W.s₀ s hs).eq_deriv _ h3 (h.rate j s hs)

theorem Q_star {s : ℝ} (hs : W.s₀ ≤ s) : star (W.Q s) = W.Q s := by
  unfold Host.Q Host.K
  rw [star_add, star_smul, h.selfH, star_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => h.selfw j s hs
  · congr 1; exact conj_ofReal _

/-- What does nothing to the matter and to all waves but j notices only the energy of wave j. -/
theorem only (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) {T : F →L[ℂ] F} (cH : Commute W.H T) (cw : ∀ i, i ≠ j → Commute T (W.w i s)) : br T (W.Q s) = br T (W.w j s) := by
  have e : br T (W.Q s) - br T (W.w j s) = br T (W.Q s - W.w j s) := by unfold br; noncomm_ring
  have c : Commute T (W.Q s - W.w j s) := by
    unfold Host.Q
    rw [(h.K_is hs (le_max_left (W.count s) (j + 1))).1]
    have m : j ∈ Finset.range (max (W.count s) (j + 1)) := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
    rw [← Finset.add_sum_erase _ _ m]
    have e2 : W.w j s + ∑ x ∈ (Finset.range (max (W.count s) (j + 1))).erase j, W.w x s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H - W.w j s = ∑ x ∈ (Finset.range (max (W.count s) (j + 1))).erase j, W.w x s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H := by abel
    rw [e2]
    exact (Commute.sum_right _ _ _ fun i hi => cw i (Finset.ne_of_mem_erase hi)).add_right (cH.symm.smul_right _)
  exact sub_eq_zero.mp (e.trans (Rooted.br_zero.mpr c))

theorem q_only (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : br (W.q σ j s) (W.Q s) = br (W.q σ j s) (W.w j s) :=
  h.only j hs (h.Hq σ j s hs) fun i ne => h.qw σ j i ne.symm s s hs hs

theorem centred_change (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : Centred (W.q σ j s) (W.w' j s) :=
  centred_rate hs (h.along σ j) (h.centred σ j) (h.rate j s hs) (h.q_only σ j hs)

/-- **What disturbs the question if wave j has left its quiet state** is of the size of the energy of this wave. -/
theorem q_le (σ : Bool) (j : ℕ) {s : ℝ} (hs : W.s₀ ≤ s) : ‖br (W.q σ j s) (W.Q s)‖ ≤ W.c j s ∧ ‖br (W.Q s) (br (W.q σ j s) (W.Q s))‖ ≤ 2 * W.c j s ^ 2 := by
  have c0 := h.c0 j hs
  have b1 : ‖br (W.q σ j s) (W.w j s)‖ ≤ W.c j s := ((h.asks σ j s hs).br_le _).trans (h.size j s hs)
  rw [h.q_only σ j hs]
  refine ⟨b1, ?_⟩
  have cH : Commute W.H (br (W.q σ j s) (W.w j s)) := ((h.Hq σ j s hs).mul_right (h.Hw j s hs)).sub_right ((h.Hw j s hs).mul_right (h.Hq σ j s hs))
  have cw : ∀ i, i ≠ j → Commute (br (W.q σ j s) (W.w j s)) (W.w i s) := fun i ne => by
    have a1 := h.qw σ j i ne.symm s s hs hs
    have a2 := h.ww j i ne.symm s s hs hs
    exact (a1.mul_left a2).sub_left (a2.mul_left a1)
  have flip : br (W.Q s) (br (W.q σ j s) (W.w j s)) = -br (br (W.q σ j s) (W.w j s)) (W.w j s) := by
    rw [← h.only j hs cH cw]; unfold br; noncomm_ring
  rw [flip, norm_neg]
  refine (Throng.br_le _ _).trans ?_
  calc _ ≤ 2 * W.c j s * W.c j s := mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) (h.size j s hs) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem K_rate {s : ℝ} (hs : W.s₀ ≤ s) : HasDerivWithinAt W.K (W.K' s) (Set.Ici W.s₀) s := by
  have near : W.count s ≤ W.count (s + 1) := h.more s (s + 1) hs (by linarith)
  rw [(h.K_is hs near).2]
  refine (HasDerivWithinAt.fun_sum fun j _ => h.rate j s hs).congr_of_eventuallyEq ?_ (h.K_is hs near).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : s < s + 1))] with t ht hlt
  exact (h.K_is ht (h.more t (s + 1) ht (le_of_lt hlt))).1

theorem Q_rate {s : ℝ} (hs : W.s₀ ≤ s) : HasDerivWithinAt W.Q (W.Q' s) (Set.Ici W.s₀) s := by
  have p := h.pos hs; have kp := h.k0
  have b : HasDerivAt (fun s : ℝ => 1 / (W.k * s) ^ 2) (-2 / (W.k ^ 2 * s ^ 3)) s := by
    have h1 := (((hasDerivAt_id s).const_mul W.k).fun_pow 2).fun_inv (by simp only [id]; positivity)
    simp only [one_div]
    refine h1.congr_deriv ?_
    simp only [id]; field_simp; norm_num; ring
  have b' : HasDerivWithinAt (fun s : ℝ => ((1 / (W.k * s) ^ 2 : ℝ) : ℂ)) ((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ) (Set.Ici W.s₀) s :=
    (ofRealCLM.hasFDerivAt).comp_hasDerivWithinAt s b.hasDerivWithinAt
  exact (h.K_rate hs).add (b'.smul_const W.H)

theorem K_le {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.K s‖ ≤ W.ε ∧ ‖W.K' s‖ ≤ W.r * W.ε / s := by
  have p := h.pos hs; have rp := h.r0
  constructor
  · exact (norm_sum_le_of_le _ fun j _ => h.size j s hs).trans (h.sum₃ s hs)
  · refine (norm_sum_le_of_le _ fun j _ => h.size' j s hs).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ W.r / s * W.ε := mul_le_mul_of_nonneg_left (h.sum₃ s hs) (by positivity)
      _ = _ := by ring

theorem Q_le {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.Q s‖ ≤ 1 / 2 := by
  have p := h.pos hs; have kp := h.k0; have p0 := h.s0
  have b : 1 / (W.k * s) ^ 2 ≤ 1 / (W.k * W.s₀) ^ 2 := by gcongr
  have : ‖((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H‖ ≤ 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]; gcongr
  have h1 := norm_add_le (W.K s) (((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H)
  have := (h.K_le hs).1
  have := h.small
  unfold Host.Q; linarith

end Host.Holds

/-- The root of 1 + K + b H and its rate of change. -/
def Root (W : Host F) (B B' : ℝ → F →L[ℂ] F) : Prop := ∀ s, W.s₀ ≤ s → star (B s) = B s ∧ B s * B s = 1 + W.Q s ∧ ‖B s - 1‖ ≤ 1 / 2 ∧
    B s * B' s + B' s * B s = W.Q' s ∧ HasDerivWithinAt B (B' s) (Set.Ici W.s₀) s

/-- **The root of 1 + K + b H**, with its rate of change. -/
theorem Host.Holds.has_root {W : Host F} (h : W.Holds) : ∃ B B' : ℝ → F →L[ℂ] F, Root W B B' := by
  have ex : ∀ s, ∃ B : F →L[ℂ] F, W.s₀ ≤ s → star B = B ∧ B * B = 1 + W.Q s ∧ ‖B - 1‖ ≤ 1 / 2 := fun s => by
    by_cases hs : W.s₀ ≤ s
    · obtain ⟨B, hB⟩ := Radix.exists_root (h.Q_star hs) (h.Q_le hs)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨1, fun x => absurd x hs⟩
  choose B hB using ex
  have ex' : ∀ s, ∃ B' : F →L[ℂ] F, W.s₀ ≤ s → B s * B' + B' * B s = W.Q' s ∧ HasDerivWithinAt B B' (Set.Ici W.s₀) s := fun s => by
    by_cases hs : W.s₀ ≤ s
    · obtain ⟨B', hB'⟩ := Rooted.root_rate (D := Set.Ici W.s₀) hs (fun t ht => (hB t ht).2.2) (fun t ht => (hB t ht).2.1) (h.Q_rate hs)
      exact ⟨B', fun _ => hB'⟩
    · exact ⟨1, fun x => absurd x hs⟩
  choose B' hB' using ex'
  exact ⟨B, B', fun s hs => ⟨(hB s hs).1, (hB s hs).2.1, (hB s hs).2.2, (hB' s hs).1, (hB' s hs).2⟩⟩

#print axioms centred_rate
#print axioms Host.Holds.q_le
#print axioms Host.Holds.centred_change
#print axioms Host.Holds.Q_rate
#print axioms Host.Holds.has_root
end Guests
