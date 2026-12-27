import Six

/- The statements for every solution also hold for all states that smooth
   solutions come close to, in the sense of the energy at one size. Such a state
   need not vanish at strong waves. -/
namespace Limits
open Filter Topology Complex Packet Paths Exact Runs Shared Fixed Trial Equation Smooth Level Undress Every Actual Weigh Spread Second
open scoped ContDiff

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n}
  {D : ℝ → Shape n → V →L[ℂ] V} {Ψ Ψ' Φ Φ' : ℝ → Shape n → V} {d p m : ℝ}

/-! ## The distance of two solutions -/

/-- **Solutions of the constraint can be added.** -/
theorem join (r : Solves w D Ψ Ψ') (r' : Solves w D Φ Φ') (z : ℂ) : Solves w D (fun s x => Ψ s x + z • Φ s x) (fun s x => Ψ' s x + z • Φ' s x) where
  smooth s hs := (r.smooth s hs).add ((r'.smooth s hs).const_smul z)
  cf := r.cf.add (r'.cf.const_smul z)
  ck := (r.ck.add (r'.ck.const_smul z)).congr fun p hp => kin_add (r.smooth _ hp.1) (r'.smooth _ hp.1) z _
  cv := r.cv.add (r'.cv.const_smul z)
  near A B h := by
    obtain ⟨K, hK, hk⟩ := r.near A B h
    obtain ⟨L, hL, hl⟩ := r'.near A B h
    refine ⟨K ∪ L, hK.union hL, fun s hs x hx => ?_⟩
    obtain ⟨a1, a2⟩ := hk s hs x fun m => hx (Or.inl m)
    obtain ⟨b1, b2⟩ := hl s hs x fun m => hx (Or.inr m)
    exact ⟨by rw [a1, b1, smul_zero, add_zero], by rw [a2, b2, smul_zero, add_zero]⟩
  d1 s hs x := (r.d1 s hs x).add ((r'.d1 s hs x).const_smul z)
  d2 s hs x := ((r.d2 s hs x).add ((r'.d2 s hs x).const_smul z)).congr_deriv (by
    rw [kin_add (r.smooth s hs) (r'.smooth s hs), map_add, map_add, map_smul, map_smul]
    module)

theorem amp_join (z : ℂ) (s : ℝ) : amp w (fun s x => Ψ s x + z • Φ s x) s = fun x => amp w Ψ s x + z • amp w Φ s x := by funext x; simp only [Equation.amp]; module
theorem mom_join (z : ℂ) (s : ℝ) : mom w (fun s x => Ψ s x + z • Φ s x) (fun s x => Ψ' s x + z • Φ' s x) s = fun x => mom w Ψ Ψ' s x + z • mom w Φ Φ' s x := by
  funext x; simp only [Equation.mom]; module

/-- **The energy of a solution at one size.** It contains the energies of the
    waves and of the matter. -/
noncomputable def cost (w : World n V) (Ψ Ψ' : ℝ → Shape n → V) (S : ℝ) : ℝ := Real.sqrt (Holds.size w (amp w Ψ) (mom w Ψ Ψ') S)

/-- **The energy at one size bounds the solution at all later sizes**, by the same
    factor for all solutions. -/
theorem held (hU : ContDiff ℝ ∞ w.U) (hD : Gentle D d p) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) {S : ℝ} (S1 : 1 ≤ S) (dip : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ψ Ψ' : ℝ → Shape n → V, Solves w D Ψ Ψ' → Sm Ψ → ∀ t, S ≤ t → ‖pack (amp w Ψ t)‖ ≤ K * cost w Ψ Ψ' S ∧ ‖pack (mom w Ψ Ψ' t)‖ ≤ K * cost w Ψ Ψ' S := by
  obtain ⟨A, hA⟩ : ∃ A, A = (d * (3 + n) + own w) / w.k := ⟨_, rfl⟩
  refine ⟨2 * Real.exp (2 * A / (m - 1) + 1 / 2), by positivity, fun Ψ Ψ' r hΨ t ht => ?_⟩
  have Q := Fairly.mild hD r hΨ m0 m1 m2
  rw [← hA] at Q
  have R := Equation.runs hD.smooth.cont r
  have B := Holds.bound R (A := A) (B := 0) Q.one Q.A0 le_rfl (fun s s1 => by
    have := Tight.plain hU R (amp_smooth hΨ) Q (g := fun _ => 1) contDiff_const s1
    rw [Tight.put_one, Tight.put_one] at this; linarith) S1 dip ht
  rw [zero_div, zero_mul, add_zero] at B
  have t0 : 0 < t := by linarith
  have l := Holds.size_low R t0 (dip t ht)
  have r0 := Real.sqrt_nonneg (Holds.size w (amp w Ψ) (mom w Ψ Ψ') t)
  have v0 : ‖pack (mom w Ψ Ψ' t)‖ ≤ Real.sqrt (Holds.size w (amp w Ψ) (mom w Ψ Ψ') t) := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l)
  have f0 := Holds.norm_le_size R t0 (dip t ht)
  simp only [cost]
  constructor <;> linarith

/-- The distance of two solutions, as an energy at the size S. -/
noncomputable def gap (w : World n V) (Ψ Ψ' Φ Φ' : ℝ → Shape n → V) (S : ℝ) : ℝ := cost w (fun s x => Ψ s x + (-1 : ℂ) • Φ s x) (fun s x => Ψ' s x + (-1 : ℂ) • Φ' s x) S

theorem minus {f h : Shape n → V} (of : Ok f) (oh : Ok h) : pack (fun x => f x + (-1 : ℂ) • h x) = pack f - pack h := by
  rw [← pack_sub of oh]; congr 1; funext x; module

/-- What is known of a solution at each size. -/
theorem fine (hU : ContDiff ℝ ∞ w.U) (hD : Gentle D d p) (r : Solves w D Ψ Ψ') (hΨ : Sm Ψ) {s : ℝ} (s0 : 0 < s) : Ok (amp w Ψ s) ∧ Ok (mom w Ψ Ψ' s) := by
  obtain ⟨h1, h2, -⟩ := ok_all hU (Equation.runs hD.smooth.cont r) (amp_smooth hΨ) s0
  exact ⟨h1, h2⟩

/-- Two solutions that are close at one size stay close. -/
theorem close (hU : ContDiff ℝ ∞ w.U) (hD : Gentle D d p) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) {S : ℝ} (S1 : 1 ≤ S) (dip : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ψ Ψ' Φ Φ' : ℝ → Shape n → V, Solves w D Ψ Ψ' → Sm Ψ → Solves w D Φ Φ' → Sm Φ → ∀ t, S ≤ t →
      ‖pack (amp w Ψ t) - pack (amp w Φ t)‖ ≤ K * gap w Ψ Ψ' Φ Φ' S ∧ ‖pack (mom w Ψ Ψ' t) - pack (mom w Φ Φ' t)‖ ≤ K * gap w Ψ Ψ' Φ Φ' S := by
  obtain ⟨K, K0, h⟩ := held hU hD m0 m1 m2 S1 dip
  refine ⟨K, K0, fun Ψ Ψ' Φ Φ' r hΨ r' hΦ t ht => ?_⟩
  have t0 : 0 < t := by linarith
  have := h _ _ (join r r' (-1)) (hΨ.add (hΦ.const_smul (-1 : ℂ))) t ht
  rwa [amp_join, mom_join, minus (fine hU hD r hΨ t0).1 (fine hU hD r' hΦ t0).1, minus (fine hU hD r hΨ t0).2 (fine hU hD r' hΦ t0).2] at this

/-! ## Limits of solutions -/

/-- A sequence of smooth solutions whose distances at the size S go to zero. Its
    limit is a state that smooth solutions come close to. -/
structure Nears (w : World n V) (D : ℝ → Shape n → V →L[ℂ] V) (Ψ Ψ' : ℕ → ℝ → Shape n → V) (S : ℝ) : Prop where
  each : ∀ j, Solves w D (Ψ j) (Ψ' j)
  sm : ∀ j, Sm (Ψ j)
  gaps : ∀ η : ℝ, 0 < η → ∃ J, ∀ i, J ≤ i → ∀ j, J ≤ j → gap w (Ψ i) (Ψ' i) (Ψ j) (Ψ' j) S ≤ η

/-- Functions that come close to one another uniformly have a limit. -/
theorem uniform {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : ℕ → ℝ → E} {S : ℝ} (h : ∀ η : ℝ, 0 < η → ∃ J, ∀ i, J ≤ i → ∀ j, J ≤ j → ∀ t, S ≤ t → ‖F i t - F j t‖ ≤ η) :
    ∃ X : ℝ → E, ∀ η : ℝ, 0 < η → ∃ J, ∀ j, J ≤ j → ∀ t, S ≤ t → ‖F j t - X t‖ ≤ η := by
  have c : ∀ t, S ≤ t → ∃ x, Tendsto (fun j => F j t) atTop (𝓝 x) := fun t ht =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun η η0 => by
      obtain ⟨J, hJ⟩ := h (η / 2) (by linarith)
      exact ⟨J, fun i hi => by rw [dist_eq_norm]; exact (hJ i hi J le_rfl t ht).trans_lt (by linarith)⟩)
  choose! X hX using c
  refine ⟨X, fun η η0 => ?_⟩
  obtain ⟨J, hJ⟩ := h η η0
  exact ⟨J, fun j hj t ht => le_of_tendsto ((tendsto_const_nhds.sub (hX t ht)).norm) ((eventually_ge_atTop J).mono fun i hi => hJ j hj i hi t ht)⟩

/-- Three small steps. -/
theorem three {E : Type*} [SeminormedAddCommGroup E] {a b x y : E} {δ : ℝ} (h1 : ‖a - x‖ ≤ δ / 4) (h2 : ‖b - y‖ ≤ δ / 4) (h3 : ‖a - b‖ ≤ δ / 2) : ‖x - y‖ ≤ δ := by
  rw [show x - y = -(a - x) + (a - b) + (b - y) by abel]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]; linarith

/-- What a time does to the quantities, as a map. -/
noncomputable def turned (H : V →L[ℂ] V) (τ : ℝ) : (V →L[ℂ] V) →L[ℂ] (V →L[ℂ] V) :=
  (ContinuousLinearMap.mul ℂ (V →L[ℂ] V) (turn H (-τ))).comp ((ContinuousLinearMap.mul ℂ (V →L[ℂ] V)).flip (turn H τ))

variable [CompleteSpace V] {Ψ Ψ' : ℕ → ℝ → Shape n → V}

/-- **The limit settles as a whole.** The sequence has a limit X with the rate Y at
    every later size, and the limit comes as close as one likes to waves with
    fixed amplitudes and matter that turns with one time. -/
theorem whole (F : Fair w C a b e) (hD : Gentle D d p) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) {S : ℝ} (S1 : 1 ≤ S) (dip : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2) (c : Nears w D Ψ Ψ' S) :
    ∃ X Y : ℝ → UniformSpace.Completion (States n V),
      (∀ η : ℝ, 0 < η → ∃ J, ∀ j, J ≤ j → ∀ t, S ≤ t → ‖(pack (amp w (Ψ j) t) : UniformSpace.Completion (States n V)) - X t‖ ≤ η ∧ ‖(pack (mom w (Ψ j) (Ψ' j) t) : UniformSpace.Completion (States n V)) - Y t‖ ≤ η) ∧
      ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, S ≤ T ∧ ∃ φ ψ : Shape n → V, Ok φ ∧ Ok ψ ∧ ∀ t, T ≤ t →
        ‖X t - ((pack (wave w 1 φ t) + pack (wave w (-1) ψ t) : States n V) : UniformSpace.Completion (States n V))‖ ≤ δ ∧
        ‖Y t - (((-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t)) : States n V) : UniformSpace.Completion (States n V))‖ ≤ δ := by
  obtain ⟨K, K0, h⟩ := close F.smooth hD m0 m1 m2 S1 dip
  have near : ∀ η : ℝ, 0 < η → ∃ J, ∀ i, J ≤ i → ∀ j, J ≤ j → ∀ t, S ≤ t → ‖pack (amp w (Ψ i) t) - pack (amp w (Ψ j) t)‖ ≤ η ∧ ‖pack (mom w (Ψ i) (Ψ' i) t) - pack (mom w (Ψ j) (Ψ' j) t)‖ ≤ η := fun η η0 => by
    obtain ⟨J, hJ⟩ := c.gaps (η / K) (by positivity)
    refine ⟨J, fun i hi j hj t ht => ?_⟩
    have g := mul_le_mul_of_nonneg_left (hJ i hi j hj) K0.le
    rw [mul_div_cancel₀ _ K0.ne'] at g
    have := h _ _ _ _ (c.each i) (c.sm i) (c.each j) (c.sm j) t ht
    exact ⟨this.1.trans g, this.2.trans g⟩
  obtain ⟨X, hX⟩ := uniform (E := UniformSpace.Completion (States n V)) (F := fun j t => (pack (amp w (Ψ j) t) : UniformSpace.Completion (States n V))) (S := S) fun η η0 => by
    obtain ⟨J, hJ⟩ := near η η0
    exact ⟨J, fun i hi j hj t ht => by rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]; exact (hJ i hi j hj t ht).1⟩
  obtain ⟨Y, hY⟩ := uniform (E := UniformSpace.Completion (States n V)) (F := fun j t => (pack (mom w (Ψ j) (Ψ' j) t) : UniformSpace.Completion (States n V))) (S := S) fun η η0 => by
    obtain ⟨J, hJ⟩ := near η η0
    exact ⟨J, fun i hi j hj t ht => by rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]; exact (hJ i hi j hj t ht).2⟩
  refine ⟨X, Y, fun η η0 => ?_, fun δ δ0 => ?_⟩
  · obtain ⟨J, hJ⟩ := hX η η0
    obtain ⟨L, hL⟩ := hY η η0
    exact ⟨max J L, fun j hj t ht => ⟨hJ j ((le_max_left _ _).trans hj) t ht, hL j ((le_max_right _ _).trans hj) t ht⟩⟩
  · obtain ⟨J, hJ⟩ := hX (δ / 2) (by linarith)
    obtain ⟨L, hL⟩ := hY (δ / 2) (by linarith)
    obtain ⟨T, -, φ, ψ, hφ, hψ, k⟩ := Six.whole F hD (c.each (max J L)) (c.sm _) m0 m1 m2 (by linarith : 0 < δ / 2)
    refine ⟨max S T, le_max_left _ _, φ, ψ, hφ, hψ, fun t ht => ?_⟩
    have a1 := hJ _ (le_max_left J L) t ((le_max_left _ _).trans ht)
    have a2 := hL _ (le_max_right J L) t ((le_max_left _ _).trans ht)
    obtain ⟨k1, k2⟩ := k t ((le_max_right _ _).trans ht)
    rw [← UniformSpace.Completion.norm_coe, UniformSpace.Completion.coe_sub] at k1 k2
    rw [norm_sub_rev] at a1 a2
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith), (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)⟩

omit [CompleteSpace V] in
theorem turned_is (H M : V →L[ℂ] V) (τ : ℝ) : turned H τ M = Clocked.later H τ M := by
  simp only [turned, Clocked.later, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mul_assoc]

omit [CompleteSpace V] in
theorem grown {f v : ℝ → Shape n → V} {ε s : ℝ} (of : Ok (f s)) (ov : Ok (v s)) : pack (grow ε f v s) = (1 / 2 : ℂ) • (pack (f s) + (I * ε : ℂ) • pack (v s)) := by
  ext x; rw [(grow_ok of ov).at_, smul_at, add_at, smul_at, of.at_, ov.at_]; rfl

/-- Two solutions that are close are close without their phases, too. -/
theorem still_close {f v g u : ℝ → Shape n → V} (T : Firm w C) {ε η t : ℝ} (hε : ε * ε = 1) (t0 : 0 < t) (of : Ok (f t)) (ov : Ok (v t)) (og : Ok (g t)) (ou : Ok (u t))
    (h1 : ‖pack (f t) - pack (g t)‖ ≤ η) (h2 : ‖pack (v t) - pack (u t)‖ ≤ η) : ‖pack (still w ε f v t) - pack (still w ε g u t)‖ ≤ η := by
  rw [← Close.apart_same T hε t0 (still_ok (w := w) (ε := ε) T og ou) of ov, back, grown of ov, grown og ou, ← smul_sub, add_sub_add_comm, ← smul_sub]
  exact mix hε h1 h2

/-- **The matter of the limit follows the one time.** The mean values of its
    quantities M are the limits μ of those of the sequence, and they come as close
    as one likes to one state θ, turned for the time of `Clock`. -/
theorem one_time (F : Fair w C a b e) (hD : Gentle D d p) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) {S : ℝ} (S1 : 1 ≤ S) (dip : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2) (c : Nears w D Ψ Ψ' S) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ (μ : ℝ → (V →L[ℂ] V) →L[ℂ] ℂ) (θ : (V →L[ℂ] V) →L[ℂ] ℂ),
      (∀ η : ℝ, 0 < η → ∃ J, ∀ j, J ≤ j → ∀ t, S ≤ t → ∀ M, ‖Clocked.matter (pack (grow ε (amp w (Ψ j)) (mom w (Ψ j) (Ψ' j)) t)) M - μ t M‖ ≤ η * ‖M‖) ∧
      ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, S ≤ T ∧ ∀ t, T ≤ t → ∀ M, ‖μ t M - θ (Clocked.later w.H (ε * Clock.time w.k w.q t) M)‖ ≤ δ * ‖M‖ := by
  have U := F.toFirm
  obtain ⟨K, K0, h⟩ := close F.smooth hD m0 m1 m2 S1 dip
  obtain ⟨L, L0, hL⟩ := held F.smooth hD m0 m1 m2 S1 dip
  have ok : ∀ j t, S ≤ t → Ok (amp w (Ψ j) t) ∧ Ok (mom w (Ψ j) (Ψ' j) t) := fun j t ht => fine F.smooth hD (c.each j) (c.sm j) (by linarith)
  have near : ∀ η : ℝ, 0 < η → ∃ J, ∀ i, J ≤ i → ∀ j, J ≤ j → ∀ t, S ≤ t →
      ‖pack (still w ε (amp w (Ψ i)) (mom w (Ψ i) (Ψ' i)) t) - pack (still w ε (amp w (Ψ j)) (mom w (Ψ j) (Ψ' j)) t)‖ ≤ η := fun η η0 => by
    obtain ⟨J, hJ⟩ := c.gaps (η / K) (by positivity)
    refine ⟨J, fun i hi j hj t ht => ?_⟩
    have g := mul_le_mul_of_nonneg_left (hJ i hi j hj) K0.le
    rw [mul_div_cancel₀ _ K0.ne'] at g
    have := h _ _ _ _ (c.each i) (c.sm i) (c.each j) (c.sm j) t ht
    exact still_close U hε (by linarith) (ok i t ht).1 (ok i t ht).2 (ok j t ht).1 (ok j t ht).2 (this.1.trans g) (this.2.trans g)
  obtain ⟨J₁, h₁⟩ := near 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B, B = L * cost w (Ψ J₁) (Ψ' J₁) S + 1 := ⟨_, rfl⟩
  have B0 : 0 < B := by
    have : 0 ≤ cost w (Ψ J₁) (Ψ' J₁) S := Real.sqrt_nonneg _
    rw [hB]; positivity
  have top : ∀ j, J₁ ≤ j → ∀ t, S ≤ t → ‖pack (still w ε (amp w (Ψ j)) (mom w (Ψ j) (Ψ' j)) t)‖ ≤ B := fun j hj t ht => by
    obtain ⟨o1, o2⟩ := ok J₁ t ht
    obtain ⟨b1, b2⟩ := hL _ _ (c.each J₁) (c.sm J₁) t ht
    have n0 : ‖pack (still w ε (amp w (Ψ J₁)) (mom w (Ψ J₁) (Ψ' J₁)) t)‖ ≤ L * cost w (Ψ J₁) (Ψ' J₁) S := by
      rw [← Lasts.size_wave (w := w) hε (top_two (still_ok (w := w) (ε := ε) U o1 o2).1) (still_ok (w := w) (ε := ε) U o1 o2).2 (by linarith : 0 < t), back, grown o1 o2]
      exact mix hε b1 b2
    have n1 := norm_le_norm_add_norm_sub' (pack (still w ε (amp w (Ψ j)) (mom w (Ψ j) (Ψ' j)) t)) (pack (still w ε (amp w (Ψ J₁)) (mom w (Ψ J₁) (Ψ' J₁)) t))
    have n2 := h₁ j hj J₁ le_rfl t ht
    rw [hB]; linarith
  obtain ⟨ν, hν⟩ := uniform (F := fun j t => Clocked.matter (pack (still w ε (amp w (Ψ j)) (mom w (Ψ j) (Ψ' j)) t))) (S := S) fun η η0 => by
    obtain ⟨J, hJ⟩ := near (η / (2 * B)) (by positivity)
    refine ⟨max J J₁, fun i hi j hj t ht => ?_⟩
    calc _ ≤ _ := Clocked.matter_close _ _
      _ ≤ η / (2 * B) * (B + B) := mul_le_mul (hJ i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj) t ht) (add_le_add (top i ((le_max_right _ _).trans hi) t ht) (top j ((le_max_right _ _).trans hj) t ht)) (by positivity) (by positivity)
      _ = η := by field_simp; ring
  obtain ⟨θ, hθ⟩ := Outcome.tends (F := ν) fun δ δ0 => by
    obtain ⟨J, hJ⟩ := hν (δ / 4) (by linarith)
    let j := max J J₁
    obtain ⟨T, -, k⟩ := Settled.settled F (Equation.runs hD.smooth.cont (c.each j)) (amp_smooth (c.sm j)) (Fairly.mild hD (c.each j) (c.sm j) m0 m1 m2) hε (δ := δ / (4 * B)) (by positivity)
    refine ⟨max S T, fun x hx t ht => ?_⟩
    have Sx := (le_max_left _ _).trans hx
    have a1 := hJ j (le_max_left _ _) t (Sx.trans ht)
    have a2 := hJ j (le_max_left _ _) x Sx
    have a3 := (Clocked.matter_close _ _).trans (mul_le_mul (k x ((le_max_right _ _).trans hx) t ht) (add_le_add (top j (le_max_right _ _) t (Sx.trans ht)) (top j (le_max_right _ _) x Sx)) (by positivity) (by positivity))
    rw [show δ / (4 * B) * (B + B) = δ / 2 by field_simp; ring] at a3
    exact three a1 a2 a3
  refine ⟨fun t => (ν t).comp (turned w.H (ε * Clock.time w.k w.q t)), θ, fun η η0 => ?_, fun δ δ0 => ?_⟩
  · obtain ⟨J, hJ⟩ := hν η η0
    refine ⟨J, fun j hj t ht M => ?_⟩
    rw [Clocked.matter_later U ε (ok j t ht).1 (ok j t ht).2, ContinuousLinearMap.comp_apply, turned_is, ← ContinuousLinearMap.sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hJ j hj t ht) (Clocked.later_le w.sym _ M) (norm_nonneg _) η0.le)
  · obtain ⟨T, hT⟩ := Outcome.near hθ δ0
    refine ⟨max S T, le_max_left _ _, fun t ht M => ?_⟩
    rw [ContinuousLinearMap.comp_apply, turned_is, ← ContinuousLinearMap.sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hT t ((le_max_right _ _).trans ht)) (Clocked.later_le w.sym _ M) (norm_nonneg _) δ0.le)

#print axioms join
#print axioms held
#print axioms close
#print axioms whole
#print axioms one_time
end Limits
