import Close

/- The matter of every solution follows one exact time: there is one state of the
   matter, that turns by Schrödinger's equation in the time of `Clock`, and the
   matter of the growing part of the solution comes close to it. -/
namespace Clocked
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Smooth Level Stands Undress Every
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A quantity M of the matter, applied at each amplitude of the waves. -/
noncomputable def on (M : V →L[ℂ] V) (F : States n V) : States n V := pack fun x => M (F x)

theorem on_at (M : V →L[ℂ] V) (F : States n V) (x : Shape n) : on M F x = M (F x) :=
  pack_at (M.continuous.comp F.2.1) (F.2.2.comp_left (map_zero M)) x

theorem on_le (M : V →L[ℂ] V) (F : States n V) : ‖on M F‖ ≤ ‖M‖ * ‖F‖ := by
  have := norm_mono (f := on M F) (g := ((‖M‖ : ℝ) : ℂ) • F) fun x => by
    rw [on_at, smul_at, norm_smul, norm_real, norm_norm]; exact M.le_opNorm _
  rwa [norm_smul, norm_real, norm_norm] at this

theorem on_sub (M : V →L[ℂ] V) (E F : States n V) : on M (E - F) = on M E - on M F := by
  ext x; rw [on_at, sub_at, sub_at, on_at, on_at, map_sub]

/-- **The mean of every quantity of the matter** in a state of matter and waves.
    This is the state of the matter alone. -/
noncomputable def matter (F : States n V) : (V →L[ℂ] V) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => inner ℂ F (on M F)
      map_add' := fun M N => by
        rw [← inner_add_right]; congr 1; ext x; rw [add_at, on_at, on_at, on_at]; rfl
      map_smul' := fun c M => by
        rw [RingHom.id_apply, smul_eq_mul, ← inner_smul_right]; congr 1; ext x; rw [smul_at, on_at, on_at]; rfl }
    (‖F‖ ^ 2) fun M => by
      have := (norm_inner_le_norm (𝕜 := ℂ) F (on M F)).trans (mul_le_mul_of_nonneg_left (on_le M F) (norm_nonneg F))
      calc _ ≤ ‖F‖ * (‖M‖ * ‖F‖) := this
        _ = _ := by ring

theorem matter_is (F : States n V) (M : V →L[ℂ] V) : matter F M = inner ℂ F (on M F) := rfl

/-- States that are close have matter in close states. -/
theorem matter_close (E F : States n V) : ‖matter E - matter F‖ ≤ ‖E - F‖ * (‖E‖ + ‖F‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => ?_
  have e : (matter E - matter F) M = inner ℂ (E - F) (on M E) + inner ℂ F (on M (E - F)) := by
    rw [ContinuousLinearMap.sub_apply, matter_is, matter_is, on_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  have n1 := (norm_inner_le_norm (𝕜 := ℂ) (E - F) (on M E)).trans (mul_le_mul_of_nonneg_left (on_le M E) (norm_nonneg _))
  have n2 := (norm_inner_le_norm (𝕜 := ℂ) F (on M (E - F))).trans (mul_le_mul_of_nonneg_left (on_le M _) (norm_nonneg _))
  calc _ ≤ ‖E - F‖ * (‖M‖ * ‖E‖) + ‖F‖ * (‖M‖ * ‖E - F‖) := (norm_add_le _ _).trans (add_le_add n1 n2)
    _ = _ := by ring

variable [CompleteSpace V]

/-- A quantity M of the matter after the time τ. -/
noncomputable def later (H : V →L[ℂ] V) (τ : ℝ) (M : V →L[ℂ] V) : V →L[ℂ] V := turn H (-τ) * M * turn H τ

theorem turn_le {H : V →L[ℂ] V} (sa : (H : V →ₗ[ℂ] V).IsSymmetric) (τ : ℝ) : ‖turn H τ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_turn sa, one_mul]

theorem later_le {H : V →L[ℂ] V} (sa : (H : V →ₗ[ℂ] V).IsSymmetric) (τ : ℝ) (M : V →L[ℂ] V) : ‖later H τ M‖ ≤ ‖M‖ := by
  have h1 := turn_le sa (-τ)
  have h2 := turn_le sa τ
  calc _ ≤ ‖turn H (-τ)‖ * ‖M‖ * ‖turn H τ‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = _ := by ring

theorem turn_inner {H : V →L[ℂ] V} (sa : (H : V →ₗ[ℂ] V).IsSymmetric) (τ : ℝ) (a b : V) : inner ℂ (turn H τ a) b = inner ℂ a (turn H (-τ) b) := by
  have h := turn_back H τ b
  have p := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (turn H τ)).mp (norm_turn sa τ) a (turn H (-τ) b)
  rwa [h] at p

/-- **Heisenberg's equation**: this is Schrödinger's equation for the quantities. -/
theorem heisenberg (H M : V →L[ℂ] V) (τ : ℝ) : HasDerivAt (fun τ => later H τ M) (later H τ (I • (H * M - M * H))) τ := by
  have h1 := turns H (hasDerivAt_neg τ)
  have h2 := turns H (hasDerivAt_id τ)
  have c : (((-1 : ℝ) : ℂ) • (turn H (-τ) * ((-I) • H))) = turn H (-τ) * (I • H) := by
    rw [mul_smul_comm, mul_smul_comm, smul_smul]; push_cast; ring_nf
  have comm : H * turn H τ = turn H τ * H := by
    have : Commute H (((τ : ℝ) : ℂ) • ((-I) • H)) := ((Commute.refl H).smul_right _).smul_right _
    exact this.exp_right ℂ
  refine ((h1.mul_const M).mul h2).congr_deriv ?_
  rw [c]
  simp only [later, id, ofReal_one, one_smul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, neg_smul, mul_neg]
  rw [← comm]; simp only [mul_assoc, sub_eq_add_neg]

variable {w : World n V} {C G : ℝ} {f v ρ : ℝ → Shape n → V}

/-- The matter of the growing part is that of the still state, after the one
    time. The phases of the waves drop out exactly. -/
theorem matter_later (T : Tame w C G) (ε : ℝ) {s : ℝ} (of : Ok (f s)) (ov : Ok (v s)) (M : V →L[ℂ] V) :
    matter (pack (grow ε f v s)) M = matter (pack (still w ε f v s)) (later w.H (ε * Clock.time w.k w.q s) M) := by
  have o := still_ok (w := w) (ε := ε) T.toFirm of ov
  rw [matter_is, matter_is, inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [on_at, on_at, (grow_ok of ov).at_, o.at_, ← back (w := w) f v ε s]
  simp only [wave, dress, later, ContinuousLinearMap.mul_apply]
  have u := phase_one ε (phase w s + bend w s * w.U x)
  have uu : (starRingEnd ℂ) (exp (-(I * ε * ((phase w s + bend w s * w.U x : ℝ) : ℂ)))) * exp (-(I * ε * ((phase w s + bend w s * w.U x : ℝ) : ℂ))) = 1 := by
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, u]; norm_num
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, uu, one_mul, turn_inner w.sym]

/-- **One exact time for the matter of every solution.** There is one state θ of
    the matter so that at each size s the matter of the growing part of the
    solution is in the state θ, turned by Schrödinger's equation for the time of
    `Clock`, up to an error that falls like a power of the size. This holds for
    all quantities M of the matter at once. -/
theorem one_time (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) (hm : m ≤ 3 * w.q - 2 * w.r) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ S K : ℝ, 1 ≤ S ∧ 0 ≤ K ∧ ∃ θ : (V →L[ℂ] V) →L[ℂ] ℂ,
      (∀ s, S ≤ s → ∀ M, ‖matter (pack (grow ε f v s)) M - θ (later w.H (ε * Clock.time w.k w.q s) M)‖ ≤ K * s ^ (-((m - 1) / 2)) * ‖M‖) ∧
      (∀ M, (∀ x, 0 ≤ (inner ℂ x (M x)).re) → 0 ≤ (θ M).re) ∧
      Tendsto (fun s => ‖pack (grow ε f v s)‖ ^ 2) atTop (𝓝 (θ 1).re) := by
  obtain ⟨S, B, S1, B0, o, h⟩ := settles T a hf Q hm hε
  have m1 := Q.one
  have δ0 : 0 < (m - 1) / 2 := by linarith
  let N := ‖pack (still w ε f v S)‖ + B
  have N0 : 0 ≤ N := add_nonneg (norm_nonneg _) B0
  have small : ∀ b, S ≤ b → b ^ (-((m - 1) / 2)) ≤ 1 := fun b hb => Real.rpow_le_one_of_one_le_of_nonpos (S1.trans hb) (by linarith)
  have nb : ∀ t, S ≤ t → ‖pack (still w ε f v t)‖ ≤ N := fun t ht => by
    have h1 := h S le_rfl t ht
    have h2 := mul_le_mul_of_nonneg_left (small S le_rfl) B0
    have h3 := norm_le_norm_add_norm_sub' (pack (still w ε f v t)) (pack (still w ε f v S))
    simp only [N]; linarith
  obtain ⟨θ, hθ, hK⟩ := Close.tends (F := fun t => matter (pack (still w ε f v t))) (S := S) (B := B * (2 * N)) δ0 fun b hb t ht => by
    have P := Real.rpow_nonneg (by linarith : 0 ≤ b) (-((m - 1) / 2))
    calc _ ≤ _ := matter_close _ _
      _ ≤ B * b ^ (-((m - 1) / 2)) * (N + N) := mul_le_mul (h b hb t ht) (add_le_add (nb t (hb.trans ht)) (nb b hb)) (by positivity) (by positivity)
      _ = _ := by ring
  have at_M : ∀ M, Tendsto (fun t => matter (pack (still w ε f v t)) M) atTop (𝓝 (θ M)) := fun M => ((ContinuousLinearMap.apply ℂ ℂ M).continuous.tendsto θ).comp hθ
  refine ⟨S, B * (2 * N), S1, by positivity, θ, fun s hs M => ?_, fun M pos => ?_, ?_⟩
  · obtain ⟨of, ov⟩ := o s hs
    rw [matter_later T ε of ov, ← ContinuousLinearMap.sub_apply]
    have P := Real.rpow_nonneg (by linarith : 0 ≤ s) (-((m - 1) / 2))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK s hs) (later_le w.sym _ M) (norm_nonneg _) (by positivity))
  · refine ge_of_tendsto' ((continuous_re.tendsto _).comp (at_M M)) fun t => ?_
    simp only [Function.comp, matter_is, inner_is]
    rw [show (∫ x, inner ℂ (pack (still w ε f v t) x) (on M (pack (still w ε f v t)) x)).re = ∫ x, (inner ℂ (pack (still w ε f v t) x) (on M (pack (still w ε f v t)) x)).re from (integral_re (fits _ _)).symm]
    exact integral_nonneg fun x => by rw [on_at]; exact pos _
  · refine ((continuous_re.tendsto _).comp (at_M 1)).congr' ((eventually_ge_atTop S).mono fun t ht => ?_)
    obtain ⟨of, ov⟩ := o t ht
    have e : on (1 : V →L[ℂ] V) (pack (still w ε f v t)) = pack (still w ε f v t) := by ext x; rw [on_at]; rfl
    have n : ‖pack (grow ε f v t)‖ = ‖pack (still w ε f v t)‖ := by
      rw [← back (w := w) f v ε t]
      have o := still_ok (w := w) (ε := ε) T.toFirm of ov
      exact Lasts.size_wave (w := w) hε (top_two o.1) o.2 (by linarith)
    simp only [Function.comp, matter_is]
    rw [e, inner_self_eq_norm_sq_to_K, n]; norm_cast

/-- The state of the matter obeys the equation of motion of quantum mechanics in
    that time. -/
theorem motion (θ : (V →L[ℂ] V) →L[ℂ] ℂ) (H M : V →L[ℂ] V) (τ : ℝ) :
    HasDerivAt (fun τ => θ (later H τ M)) (θ (later H τ (I • (H * M - M * H)))) τ :=
  (θ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (heisenberg H M τ)

#print axioms matter_close
#print axioms heisenberg
#print axioms matter_later
#print axioms one_time
#print axioms motion
end Clocked
