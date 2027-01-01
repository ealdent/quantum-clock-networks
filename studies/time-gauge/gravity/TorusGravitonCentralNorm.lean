import TorusGravitonCentralBuilt

/-! # Exact tail commutation and its norm-closed extension

The estimates hold simultaneously for every resolution and every event
of the two-channel detector. Amplification is left to the matrix element
argument, where the approximating test is chosen before taking limits.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


theorem avoid (S : Finset Site) :
    ∀ᶠ n : ℕ in atTop, Disjoint (band n ∪ wedge n) S := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp hn
  have hs : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, siteFreq i < (n:ℝ) ∧ siteFreq i < (n:ℝ)^5 :=
    (Finset.eventually_all S).mpr fun i _ =>
      (hn.eventually (eventually_gt_atTop _)).and (hm.eventually (eventually_gt_atTop _))
  filter_upwards [hs] with n h
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  rcases Finset.mem_union.mp hi with hb|hw
  · exact (not_lt_of_ge (band_freq hb).1) (h i hi').1
  exact (not_lt_of_ge (wedge_freq hw).1) (h i hi').2

theorem reader_tail {O : ℕ → End} {F : ℕ → Finset Site}
    (hO : ∀ᶠ n in atTop, Supported (F n) (O n))
    (hd : ∀ᶠ n in atTop, Disjoint (band n) (F n)) :
    ∀ᶠ n in atTop, Commute (reader n) (O n) :=
  (hO.and hd).mono fun _ h => reader_commute h.1 h.2

theorem phaseMeter_tail {O : ℕ → End} {F : ℕ → Finset Site}
    (hO : ∀ᶠ n in atTop, Supported (F n) (O n))
    (hd : ∀ᶠ n in atTop, Disjoint (wedge n) (F n)) :
    ∀ᶠ n in atTop, Commute (phaseMeter n) (O n) :=
  (hO.and hd).mono fun _ h => phaseMeter_commute h.1 h.2

theorem Local.tail (ha : Local A) :
    ∀ᶠ n : ℕ in atTop, ∀ D, Built (band n ∪ wedge n) D → Commute D A := by
  obtain ⟨S,h⟩ := ha
  filter_upwards [avoid S] with n hd D hD
  exact hD.commutes h hd

theorem Local.meters (ha : Local A) :
    ∀ᶠ n in atTop, Commute (reader n) A ∧ Commute (phaseMeter n) A := by
  filter_upwards [ha.tail] with n hn
  exact ⟨hn _ ((built_reader n).mono Finset.subset_union_left),
    hn _ ((built_phaseMeter n).mono Finset.subset_union_right)⟩

theorem Local.detector (ha : Local A) :
    ∀ᶠ n in atTop, ∀ m (U : Finset (Joint.Outcome m)),
      Commute (Joint.event (reader n) (phaseMeter n) m U) A := by
  filter_upwards [ha.tail] with n hn m U
  exact hn _ (built_detector n m U)

private theorem defect {D : End} (hn : ‖D‖ ≤ 1) (hc : Commute D B) :
    ‖D*A - A*D‖ ≤ 2 * ‖A-B‖ := by
  have e : D*A - A*D = D*(A-B) - (A-B)*D := by
    rw [mul_sub,sub_mul,hc.eq]
    abel
  rw [e,two_mul]
  exact (norm_sub_le (D*(A-B)) ((A-B)*D)).trans (add_le_add
    ((norm_mul_le D (A-B)).trans (mul_le_of_le_one_left (norm_nonneg (A-B)) hn))
    ((norm_mul_le (A-B) D).trans (mul_le_of_le_one_right (norm_nonneg (A-B)) hn)))

/-- One threshold works for every contraction in the measured pair algebra. -/
theorem QuasiLocal.tail (ha : QuasiLocal A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D, Built (band n ∪ wedge n) D → ‖D‖ ≤ 1 →
      ‖D*A - A*D‖ < ε := by
  obtain ⟨B,hb,hc⟩ := ha.approx (half_pos he)
  filter_upwards [hb.tail] with n hn D hD hN
  exact (defect hN (hn _ hD)).trans_lt (by linarith only [hc])

theorem central (ha : QuasiLocal A) {D : ℕ → End}
    (hd : ∀ n, Built (band n ∪ wedge n) (D n)) (hn : ∀ n, ‖D n‖ ≤ 1) :
    Tendsto (fun n => ‖D n * A - A * D n‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ha.tail he] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg (D n * A - A * D n))]
  exact h _ (hd n) (hn n)

theorem reader_central (ha : QuasiLocal A) :
    Tendsto (fun n => ‖reader n * A - A * reader n‖) atTop (𝓝 0) :=
  central ha (fun n => (built_reader n).mono Finset.subset_union_left) reader_norm

theorem phaseMeter_central (ha : QuasiLocal A) :
    Tendsto (fun n => ‖phaseMeter n * A - A * phaseMeter n‖) atTop (𝓝 0) :=
  central ha (fun n => (built_phaseMeter n).mono Finset.subset_union_right) phaseMeter_norm

/-- Elementary norm estimate for an effect from its form bounds. -/
theorem effect_norm (h : IsSelfAdjoint A)
    (he : ∀ x, Sample.ev x A ∈ Set.Icc 0 (‖x‖^2)) : ‖A‖ ≤ 1 := by
  refine A.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  have hx : ⟪A x, A x⟫_ℂ = ⟪x, A (A x)⟫_ℂ := h.isSymmetric _ _
  have e : Sample.ev (x - A x) A = Sample.ev x A - 2 * ‖A x‖^2 + Sample.ev (A x) A := by
    simp only [Sample.ev_eq,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,← hx]
    rw [show (⟪A x,A x⟫_ℂ).re = ‖A x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
    (by linarith only [(he (x-A x)).1,e,(he x).2,(he (A x)).2])

theorem detector_norm (n m : ℕ) (U : Finset (Joint.Outcome m)) :
    ‖Joint.event (reader n) (phaseMeter n) m U‖ ≤ 1 :=
  effect_norm (Joint.event_sa (reader_sa n) (phaseMeter_sa n) (meters_commute n n) m U)
    (fun x => Joint.event_range (reader_sa n) (reader_norm n) (phaseMeter_sa n)
      (phaseMeter_norm n) (meters_commute n n) m x U)

theorem detector_central (ha : QuasiLocal A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m (U : Finset (Joint.Outcome m)),
      let D := Joint.event (reader n) (phaseMeter n) m U
      ‖D*A - A*D‖ < ε := by
  filter_upwards [ha.tail he] with n h m U
  exact h _ (built_detector n m U) (detector_norm n m U)

#print axioms reader_tail
#print axioms phaseMeter_tail
#print axioms Local.meters
#print axioms reader_central
#print axioms phaseMeter_central
#print axioms detector_norm
#print axioms detector_central

end ADM.Quantum.Osgood.Pair.Central
