import Lawstands
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/- **Inside a black hole the size of the sphere is an exact clock for every content whose energy depends only on this size.**

Behind the horizon of a black hole without rotation, space is a tube. Its cross-section is a sphere with the radius `b`, and lengths along the tube are multiplied by `a`. Both change with time. Use `b` and `c = a ^ 2 * b`. In the pace in which the sphere shrinks evenly, the energy of this space is `-(p_b p_c) / κ - κ`. The number `κ` is the length of the tube divided by `2 G`. The theory of relativity asks that the whole energy is zero. With a charge this gives the known inside, `a ^ 2 = 2 m / b - 1 - q ^ 2 / b ^ 2` (`classical`).

Now let the inside have a quantum content. It has any states `W` and the energy `h b`, which may depend on the size of the sphere and does not depend on `a`. This is so for things that are spread evenly along the tube and have a fixed energy for each length, such as electric or magnetic fields along it, strings along it and energy of empty space. The theorems allow any inner states of the content, and levels that pass into each other. With `p = - i ∂` the equation without time is

`∂_b ∂_c Ψ = κ (κ - h b) Ψ`   (`Solves`).

It contains no time, and it is linear in the momentum that belongs to the size of the sphere. Take any solution that fades for very large positive and negative `c` (`Fades`), and ask for the size `b` of the sphere and for the momentum `k` that belongs to `c`. Then for each `k ≠ 0` the content has exactly one story. It follows Schrödinger's equation in the size `b` (`moves`, `story`), its law is unique and does not know the state (`one_law_inside`), and the size `b` runs over every bounded interval, and so over all numbers. There is no error term, and nothing has to be large or weak. For every weight of the momenta all sizes have the same weight (`same_weight`). For `k = κ` this is Schrödinger's equation with the energy `h` while the sphere shrinks evenly (`falls`). In this pace the proper time goes on by `1 / a` in a unit, and `h` is the proper energy divided by `a`, so the content goes on as it does in its proper time. Other `k > 0` are the same black hole with another unit of length along the tube, and `k < 0` belongs to a sphere that grows. If the energy of the content stays finite at the centre, the content has a last state there, and it still contains everything (`last`).

That the empty inside contains such a clock is known (Fragolino and Rastgoo 2026, with the variables of D'Ambrosio and Rovelli 2018). Without a content the two sizes can be exchanged. New here is the content, which makes the size of the sphere the variable that must be the clock, and that every fading solution is treated.

What this does not show. Space has only the two sizes `a` and `b`. The order of the factors is the simplest one. Energies that depend on `a`, such as those of particles at rest or of light that moves, are not included. An energy without `a` means a pressure along the tube that is minus the density of the energy. The known things of this kind keep their levels, so only the phases between the levels change. `c` may be negative, which is the outside of the black hole, where `b` is a radius and not a time. Fading solutions are found in `Holepacket`, for contents with finitely many fixed levels whose energies may depend on `b`. For all others there are the waves with one momentum (`waves`), which do not fade. -/
namespace Insidehole
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Filter Topology Set OneTime Inlight Lawstands ContinuousLinearMap

/-- The whole energy of the inside, for the pace in which the sphere shrinks evenly. The content has the energy `e b`. -/
noncomputable def balance (κ : ℝ) (e : ℝ → ℝ) (b pb pc : ℝ) : ℝ := -(pb * pc) / κ - κ + e b

/-- **The classical inside comes out.** Let the content be a charge, with the energy `κ q ^ 2 / b ^ 2`. Take `p_c = κ`. Then the whole energy is zero, the sizes move as the energy says (`b' = - p_c / κ`, `c' = - p_b / κ`), and `c / b = a ^ 2` is the known `2 m / b - 1 - q ^ 2 / b ^ 2`. -/
theorem classical {κ : ℝ} (κ0 : κ ≠ 0) (m q r : ℝ) {t : ℝ} (ht : r - t ≠ 0) :
    balance κ (fun b => κ * q ^ 2 / b ^ 2) (r - t) (κ * (q ^ 2 / (r - t) ^ 2 - 1)) κ = 0 ∧
      HasDerivAt (fun t => r - t) (-κ / κ) t ∧
      HasDerivAt (fun t => 2 * m - (r - t) - q ^ 2 / (r - t)) (-(κ * (q ^ 2 / (r - t) ^ 2 - 1)) / κ) t ∧
      (2 * m - (r - t) - q ^ 2 / (r - t)) / (r - t) = 2 * m / (r - t) - 1 - q ^ 2 / (r - t) ^ 2 := by
  have d : HasDerivAt (fun t => r - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub r
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold balance
    field_simp
    ring
  · rwa [neg_div, div_self κ0]
  · have e := ((d.const_sub (2 * m)).sub ((hasDerivAt_const t (q ^ 2)).div d ht))
    refine e.congr_deriv ?_
    field_simp
    ring
  · field_simp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The equation without time for the inside of a black hole.** `Ψ b c` is the state of the content for the size `b` of the sphere and for `c = a ^ 2 * b`, and `G` is its slope in `c`. `I` contains the sizes of the sphere that are looked at. The equation is `∂_b ∂_c Ψ = κ (κ - h b) Ψ`, that is `(p_b p_c / κ + κ - h b) Ψ = 0`. -/
structure Solves (κ : ℝ) (h : ℝ → W →L[ℂ] W) (I : Set ℝ) (Ψ G : ℝ → ℝ → W) : Prop where
  along : ∀ b ∈ I, ∀ c, HasDerivAt (Ψ b) (G b c) c
  inward : ∀ b ∈ I, ∀ c, HasDerivAt (fun b => G b c) ((κ : ℂ) • ((κ : ℂ) • Ψ b c - h b (Ψ b c))) b

/-- The state fades for very large positive and negative `c`. -/
structure Fades (I : Set ℝ) (Ψ G : ℝ → ℝ → W) : Prop where
  whole : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (I ×ˢ univ)
  small : ∃ B : ℝ → ℝ, Integrable B ∧ ∀ b ∈ I, ∀ c, ‖Ψ b c‖ ≤ B c
  slope : ∀ b ∈ I, Integrable (G b)
  up : ∀ b ∈ I, Tendsto (Ψ b) atTop (𝓝 0)
  down : ∀ b ∈ I, Tendsto (Ψ b) atBot (𝓝 0)

/-- The part of the state with the momentum `k`. -/
noncomputable def part (k : ℝ) (Ψ : ℝ → ℝ → W) (b : ℝ) : W := ∫ c, turn (-k * c) • Ψ b c

/-- The energy by which the content moves with the size of the sphere, in the part with the momentum `k`. -/
noncomputable def pull (κ k : ℝ) (h : ℝ → W →L[ℂ] W) (b : ℝ) : W →L[ℂ] W := ((κ / k : ℝ) : ℂ) • ((κ : ℂ) • 1 - h b)

theorem turn_cont' (k : ℝ) : Continuous fun c : ℝ => turn (-k * c) := turn_cont (-k)

theorem turn_slope (k c : ℝ) : HasDerivAt (fun c : ℝ => turn (-k * c)) (-(Complex.I * k) * turn (-k * c)) c := by
  have := Anyroom.turn_moves (-k) c
  refine this.congr_deriv ?_
  push_cast
  ring

section whole
variable [CompleteSpace W]

/-- A change that fades on both sides adds up to nothing. -/
theorem adds_to_nothing {f f' : ℝ → W} (d : ∀ c, HasDerivAt f (f' c) c) (i : Integrable f') (u : Tendsto f atTop (𝓝 0)) (l : Tendsto f atBot (𝓝 0)) : ∫ c, f' c = 0 := by
  have mono : Monotone fun n : ℕ => Ioc (-(n : ℝ)) n := fun m n mn => Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast mn)) (by exact_mod_cast mn)
  have all : ⋃ n : ℕ, Ioc (-(n : ℝ)) n = univ := by
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |c|
    exact mem_iUnion.mpr ⟨n, (abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩
  have t1 := tendsto_setIntegral_of_monotone (μ := volume) (f := f') (fun n => measurableSet_Ioc) mono (by rw [all]; exact i.integrableOn)
  rw [all, setIntegral_univ] at t1
  have e : ∀ n : ℕ, ∫ c in Ioc (-(n : ℝ)) n, f' c = f n - f (-(n : ℝ)) := fun n => by
    rw [← intervalIntegral.integral_of_le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => d c) i.intervalIntegrable
  simp only [e] at t1
  have t2 : Tendsto (fun n : ℕ => f n - f (-(n : ℝ))) atTop (𝓝 (0 - 0)) :=
    (u.comp tendsto_natCast_atTop_atTop).sub (l.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [sub_zero] at t2
  exact tendsto_nhds_unique t1 t2

variable {κ k : ℝ} {h : ℝ → W →L[ℂ] W} {I : Set ℝ} {Ψ G : ℝ → ℝ → W}

omit [CompleteSpace W] in
theorem turned_small (F : Fades I Ψ G) {b : ℝ} (hb : b ∈ I) : Integrable fun c => turn (-k * c) • Ψ b c := by
  obtain ⟨B, iB, le⟩ := F.small
  have c : Continuous (Ψ b) := by
    have := F.whole.comp_continuous (f := fun c : ℝ => (b, c)) (by fun_prop) (fun c => ⟨hb, mem_univ c⟩)
    exact this
  refine iB.mono' ((turn_cont' k).smul c).aestronglyMeasurable (Eventually.of_forall fun c => ?_)
  rw [norm_smul, turn_norm, one_mul]
  exact le b hb c

omit [CompleteSpace W] in
theorem turned_slope (F : Fades I Ψ G) {b : ℝ} (hb : b ∈ I) : Integrable fun c => turn (-k * c) • G b c := by
  refine (F.slope b hb).norm.mono' ((turn_cont' k).aestronglyMeasurable.smul (F.slope b hb).aestronglyMeasurable) (Eventually.of_forall fun c => ?_)
  rw [norm_smul, turn_norm, one_mul]

/-- The change along the length, in the part with the momentum `k`. -/
theorem slope_part (S : Solves κ h I Ψ G) (F : Fades I Ψ G) {b : ℝ} (hb : b ∈ I) : ∫ c, turn (-k * c) • G b c = (Complex.I * k) • part k Ψ b := by
  have d : ∀ c, HasDerivAt (fun c => turn (-k * c) • Ψ b c) (turn (-k * c) • G b c - (Complex.I * k) • (turn (-k * c) • Ψ b c)) c := fun c => by
    refine ((turn_slope k c).smul (S.along b hb c)).congr_deriv ?_
    rw [show -(Complex.I * (k : ℂ)) * turn (-k * c) = -((Complex.I * k) * turn (-k * c)) by ring, neg_smul, mul_smul, sub_eq_add_neg]
  have z : ∀ {l : Filter ℝ}, Tendsto (Ψ b) l (𝓝 0) → Tendsto (fun c => turn (-k * c) • Ψ b c) l (𝓝 0) := fun t => by
    rw [tendsto_zero_iff_norm_tendsto_zero] at t ⊢
    simpa only [norm_smul, turn_norm, one_mul] using t
  have i1 := turned_slope (k := k) F hb
  have i2 : Integrable fun c => (Complex.I * (k : ℂ)) • (turn (-k * c) • Ψ b c) := (turned_small (k := k) F hb).smul (Complex.I * k)
  have := adds_to_nothing d (i1.sub i2) (z (F.up b hb)) (z (F.down b hb))
  rw [integral_sub i1 i2, integral_smul] at this
  exact sub_eq_zero.mp this

omit [CompleteSpace W] in
/-- Each part is continuous in the size of the sphere. -/
theorem part_cont (F : Fades I Ψ G) : ContinuousOn (part k Ψ) I := by
  obtain ⟨B, iB, le⟩ := F.small
  refine continuousOn_of_dominated (bound := B) (fun b hb => (turned_small F hb).aestronglyMeasurable) (fun b hb => Eventually.of_forall fun c => ?_) iB (Eventually.of_forall fun c => ?_)
  · rw [norm_smul, turn_norm, one_mul]
    exact le b hb c
  · refine ContinuousOn.const_smul (F.whole.comp (f := fun b : ℝ => (b, c)) (by fun_prop) fun b hb => ⟨hb, mem_univ c⟩) _

/-- The equation, added up over the length. -/
theorem part_steps (hh : Continuous h) (conv : I.OrdConnected) (S : Solves κ h I Ψ G) (F : Fades I Ψ G) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (Complex.I * k) • part k Ψ b - (Complex.I * k) • part k Ψ a = ∫ s in a..b, (κ : ℂ) • ((κ : ℂ) • part k Ψ s - h s (part k Ψ s)) := by
  have sub : uIcc a b ⊆ I := conv.uIcc_subset ha hb
  obtain ⟨B, iB, le⟩ := F.small
  let J : ℝ → ℝ → W := fun s c => turn (-k * c) • ((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s (Ψ s c)))
  have cJ : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (uIcc a b ×ˢ univ) := by
    have c1 : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (uIcc a b ×ˢ univ) := F.whole.mono (prod_mono sub le_rfl)
    have c2 : ContinuousOn (fun p : ℝ × ℝ => h p.1 (Ψ p.1 p.2)) (uIcc a b ×ˢ univ) := (hh.comp continuous_fst).continuousOn.clm_apply c1
    exact ((turn_cont' k).comp continuous_snd).continuousOn.smul (((c1.const_smul (κ : ℂ)).sub c2).const_smul (κ : ℂ))
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn (f := h) hh.continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM a left_mem_uIcc)
  have bd : ∀ s ∈ uIcc a b, ∀ c, ‖J s c‖ ≤ |κ| * (|κ| + M) * B c := fun s hs c => by
    have l1 := le s (sub hs) c
    have l2 : ‖h s (Ψ s c)‖ ≤ M * B c := ((h s).le_opNorm _).trans (mul_le_mul (hM s hs) l1 (norm_nonneg _) M0)
    have l3 : ‖(κ : ℂ) • Ψ s c - h s (Ψ s c)‖ ≤ |κ| * B c + M * B c := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ l2)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left l1 (abs_nonneg _)
    simp only [J]
    rw [norm_smul, turn_norm, one_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left l3 (abs_nonneg κ)]
  have iJ : Integrable (fun p : ℝ × ℝ => J p.1 p.2) ((volume.restrict (uIoc a b)).prod volume) := by
    have m : AEStronglyMeasurable (fun p : ℝ × ℝ => J p.1 p.2) ((volume.restrict (uIoc a b)).prod volume) := by
      have := (cJ.mono (prod_mono uIoc_subset_uIcc le_rfl)).aestronglyMeasurable (μ := (volume.prod volume : Measure (ℝ × ℝ))) (measurableSet_uIoc.prod MeasurableSet.univ)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
    have i : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (|κ| * (|κ| + M) * B p.2)) ((volume.restrict (uIoc a b)).prod volume) := by
      have f : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (uIoc a b)) := integrableOn_const (by rw [uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      exact f.mul_prod (iB.const_mul (|κ| * (|κ| + M)))
    refine i.mono' m ?_
    have e : (volume.restrict (uIoc a b)).prod (volume : Measure ℝ) = (volume.prod volume).restrict (uIoc a b ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    refine (ae_restrict_iff' (measurableSet_uIoc.prod MeasurableSet.univ)).mpr (Eventually.of_forall fun p hp => ?_)
    rw [one_mul]
    exact bd p.1 (uIoc_subset_uIcc hp.1) p.2
  have step : ∀ c, turn (-k * c) • G b c - turn (-k * c) • G a c = ∫ s in a..b, J s c := fun c => by
    have cs : ContinuousOn (fun s => (κ : ℂ) • ((κ : ℂ) • Ψ s c - h s (Ψ s c))) (uIcc a b) := by
      have c1 : ContinuousOn (fun s => Ψ s c) (uIcc a b) := F.whole.comp (f := fun s : ℝ => (s, c)) (by fun_prop) fun s hs => ⟨sub hs, mem_univ c⟩
      exact ((c1.const_smul (κ : ℂ)).sub (hh.continuousOn.clm_apply c1)).const_smul (κ : ℂ)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => S.inward s (sub hs) c) cs.intervalIntegrable
    rw [← smul_sub, ← this]
    exact (intervalIntegral.integral_smul _ _).symm
  rw [← slope_part S F hb, ← slope_part S F ha, ← integral_sub (turned_slope F hb) (turned_slope F ha)]
  simp only [step]
  have swap : ∫ c, ∫ s in a..b, J s c = ∫ s in a..b, ∫ c, J s c := by
    have e := integral_integral_swap (f := fun s c => J s c) iJ
    rcases le_total a b with ab | ab
    · simp only [intervalIntegral.integral_of_le ab]
      rw [uIoc_of_le ab] at e
      exact e.symm
    · simp only [intervalIntegral.integral_of_ge ab]
      rw [uIoc_of_ge ab] at e
      rw [integral_neg, e]
  rw [swap]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have i := turned_small (k := k) F (sub hs)
  have e : (fun c => J s c) = fun c => ((κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h s)) (turn (-k * c) • Ψ s c) := funext fun c => by
    simp only [J, smul_apply, sub_apply, one_apply, map_smul]
  simp only [e]
  rw [ContinuousLinearMap.integral_comp_comm _ i]
  simp only [smul_apply, sub_apply, one_apply, part]

/-- **The size of the sphere is a time for everything inside, without any error.** The content that belongs to the size `b` and the momentum `k` follows Schrödinger's equation in `b`. -/
theorem moves (hh : Continuous h) (op : IsOpen I) (conv : I.OrdConnected) (S : Solves κ h I Ψ G) (F : Fades I Ψ G) (k0 : k ≠ 0) {b : ℝ} (hb : b ∈ I) :
    HasDerivAt (part k Ψ) (-Complex.I • pull κ k h b (part k Ψ b)) b := by
  let f : ℝ → W := fun s => (κ : ℂ) • ((κ : ℂ) • part k Ψ s - h s (part k Ψ s))
  have cf : ContinuousOn f I := (((part_cont F).const_smul (κ : ℂ)).sub (hh.continuousOn.clm_apply (part_cont F))).const_smul (κ : ℂ)
  have d : HasDerivAt (fun u => ∫ s in b..u, f s) (f b) b :=
    intervalIntegral.integral_hasDerivAt_right (by simp) (cf.stronglyMeasurableAtFilter op b hb) (cf.continuousAt (op.mem_nhds hb))
  have ik : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast k0)
  have e : part k Ψ =ᶠ[𝓝 b] fun u => part k Ψ b + (Complex.I * k)⁻¹ • ∫ s in b..u, f s := by
    filter_upwards [op.mem_nhds hb] with u hu
    have := part_steps (k := k) hh conv S F hb hu
    rw [← smul_sub] at this
    rw [← this, smul_smul, inv_mul_cancel₀ ik, one_smul, add_sub_cancel]
  refine (((d.const_smul (Complex.I * (k : ℂ))⁻¹).const_add (part k Ψ b)).congr_of_eventuallyEq e).congr_deriv ?_
  simp only [f, pull, smul_apply, sub_apply, one_apply]
  rw [smul_smul, smul_smul]
  congr 1
  have : (k : ℂ) ≠ 0 := by exact_mod_cast k0
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring


/-- The energy that moves the content is real. -/
theorem pull_real (sym : ∀ b, adjoint (h b) = h b) (b : ℝ) : adjoint (pull κ k h b) = pull κ k h b := by
  have r : ∀ x : ℝ, conj (x : ℂ) = x := Complex.conj_ofReal
  simp only [pull, map_smulₛₗ, map_sub, r, sym, ← star_eq_adjoint, star_one]

/-- A law in the size of the sphere. It knows the content and the momentum `k`, and not the state. -/
def Law (κ k : ℝ) (h : ℝ → W →L[ℂ] W) (M : ℝ → W ≃ₗᵢ[ℂ] W) : Prop := Evolves (fun _ => LinearIsometryEquiv.refl ℂ W) M (pull κ k h)

/-- **There is exactly one such law.** -/
theorem one_law_inside (hh : Continuous h) (sym : ∀ b, adjoint (h b) = h b) (κ k : ℝ) : ∃! M, Law κ k h M := by
  obtain ⟨M, hM⟩ := exists_law (U₀ := fun _ => LinearIsometryEquiv.refl ℂ W) (K := pull κ k h) (fun x => continuous_const) (pull_real sym) fun x =>
    ((continuous_const.sub hh).const_smul ((κ / k : ℝ) : ℂ)).clm_apply continuous_const
  exact ⟨M, hM, fun M' h' => one_law h' hM⟩

/-- **Every solution is one story for each momentum, without any error.** -/
theorem story (hh : Continuous h) (op : IsOpen I) (conv : I.OrdConnected) (S : Solves κ h I Ψ G) (F : Fades I Ψ G) (k0 : k ≠ 0) {M : ℝ → W ≃ₗᵢ[ℂ] W} (L : Law κ k h M) :
    ∃ w : W, ∀ b ∈ I, part k Ψ b = M b w := by
  rcases I.eq_empty_or_nonempty with e | ⟨a, ha⟩
  · exact ⟨0, fun b hb => absurd hb (by rw [e]; exact notMem_empty b)⟩
  refine ⟨(M a).symm (part k Ψ a), fun b hb => ?_⟩
  have key : ∀ x : W, ⟪M b x, part k Ψ b⟫_ℂ = ⟪M a x, part k Ψ a⟫_ℂ := fun x => by
    have d : ∀ s ∈ I, HasDerivAt (fun s => ⟪M s x, part k Ψ s⟫_ℂ) 0 s := fun s hs => by
      have m : HasDerivAt (fun s => M s x) (-Complex.I • pull κ k h s (M s x)) s := by simpa using L.moves x s
      refine (m.inner ℂ (moves hh op conv S F k0 hs)).congr_deriv ?_
      have e : ⟪pull κ k h s (M s x), part k Ψ s⟫_ℂ = ⟪M s x, pull κ k h s (part k Ψ s)⟫_ℂ := by rw [← adjoint_inner_right, L.sym]
      rw [inner_smul_right, inner_smul_left, e, map_neg, Complex.conj_I]
      ring
    have sub : uIcc a b ⊆ I := conv.uIcc_subset ha hb
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun s hs => d s (sub hs)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.mp this.symm)
  refine ext_inner_left ℂ fun y => ?_
  have := key ((M b).symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at this
  rw [this, ← LinearIsometryEquiv.inner_map_map (M b).symm y, LinearIsometryEquiv.symm_apply_apply, ← LinearIsometryEquiv.inner_map_map (M a) ((M b).symm y), LinearIsometryEquiv.apply_symm_apply]

/-- **From one size to any other.** What the size `b` leaves of the content follows from what the size `a` leaves, by the law. The chances add up to the same. -/
theorem from_size (hh : Continuous h) (op : IsOpen I) (conv : I.OrdConnected) (S : Solves κ h I Ψ G) (F : Fades I Ψ G) (k0 : k ≠ 0) {M : ℝ → W ≃ₗᵢ[ℂ] W} (L : Law κ k h M) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    part k Ψ b = M b ((M a).symm (part k Ψ a)) ∧ ‖part k Ψ b‖ = ‖part k Ψ a‖ := by
  obtain ⟨w, hw⟩ := story hh op conv S F k0 L
  rw [hw a ha, hw b hb, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact ⟨rfl, rfl⟩

/-- **All sizes of the sphere have the same weight,** as all times of a clock should, whatever weight the momenta get. -/
theorem same_weight (hh : Continuous h) (sym : ∀ b, adjoint (h b) = h b) (op : IsOpen I) (conv : I.OrdConnected) (S : Solves κ h I Ψ G) (F : Fades I Ψ G) (ρ : ℝ → ℝ) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∫ k, ρ k * ‖part k Ψ b‖ ^ 2 = ∫ k, ρ k * ‖part k Ψ a‖ ^ 2 := by
  refine integral_congr_ae ?_
  have : ∀ᵐ k : ℝ, k ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with k k0
  obtain ⟨M, hM, _⟩ := one_law_inside hh sym κ k
  rw [(from_size hh op conv S F k0 hM ha hb).2]

/-- **While the sphere shrinks evenly.** Let `b = r - t`, in the part with `k = κ`. Then the content follows Schrödinger's equation in `t` with its own energy `h`. The number `κ` only turns the phase. `t` is not the proper time. That goes on by `1 / a` in a unit of `t`, and the proper energy is `a h`, so the product is the same. -/
theorem falls (hh : Continuous h) (op : IsOpen I) (conv : I.OrdConnected) (S : Solves κ h I Ψ G) (F : Fades I Ψ G) (κ0 : κ ≠ 0) {r t : ℝ} (hb : r - t ∈ I) :
    HasDerivAt (fun t => turn (-κ * t) • part κ Ψ (r - t)) (-Complex.I • h (r - t) (turn (-κ * t) • part κ Ψ (r - t))) t := by
  have d : HasDerivAt (fun t => r - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub r
  have m := (moves hh op conv S F κ0 hb).scomp t d
  refine ((turn_slope κ t).smul m).congr_deriv ?_
  simp only [pull, div_self κ0, Complex.ofReal_one, one_smul, sub_apply, smul_apply, one_apply, map_smul, neg_smul, smul_sub, smul_neg, neg_neg, neg_mul, Function.comp_apply]
  module

/-- **The content has a last state.** Nothing in the equation stops at the centre, if the energy of the content stays finite there. When the size of the sphere goes to zero, the content goes to one state, and this state still contains everything. -/
theorem last (hh : Continuous h) {r : ℝ} (r0 : 0 < r) (S : Solves κ h (Ioo 0 r) Ψ G) (F : Fades (Ioo 0 r) Ψ G) (k0 : k ≠ 0) {M : ℝ → W ≃ₗᵢ[ℂ] W} (L : Law κ k h M) :
    ∃ e : W, Tendsto (part k Ψ) (𝓝[>] 0) (𝓝 e) ∧ ∀ b ∈ Ioo 0 r, part k Ψ b = M b ((M 0).symm e) := by
  obtain ⟨w, hw⟩ := story hh isOpen_Ioo ordConnected_Ioo S F k0 L
  refine ⟨M 0 w, ?_, fun b hb => by rw [hw b hb, LinearIsometryEquiv.symm_apply_apply]⟩
  have c : Tendsto (fun b => M b w) (𝓝[>] 0) (𝓝 (M 0 w)) := ((law_cont (fun x => continuous_const) L w).tendsto 0).mono_left nhdsWithin_le_nhds
  refine c.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT r0] with b hb
  exact (hw b hb).symm

/-- **There are solutions for every content and every momentum.** They are waves in `c` with one momentum, and do not fade. -/
theorem waves {M : ℝ → W ≃ₗᵢ[ℂ] W} (k0 : k ≠ 0) (L : Law κ k h M) (w : W) (I : Set ℝ) :
    Solves κ h I (fun b c => turn (k * c) • M b w) fun b c => (Complex.I * k * turn (k * c)) • M b w where
  along b _ c := (Anyroom.turn_moves k c).smul_const (M b w)
  inward b _ c := by
    have m : HasDerivAt (fun s => M s w) (-Complex.I • pull κ k h b (M b w)) b := by simpa using L.moves w b
    refine (m.const_smul (Complex.I * k * turn (k * c))).congr_deriv ?_
    simp only [pull, smul_apply, sub_apply, one_apply, map_smul]
    rw [← smul_comm (turn (k * c)) (κ : ℂ), ← smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1
    have : (k : ℂ) ≠ 0 := by exact_mod_cast k0
    push_cast
    field_simp
    linear_combination (-(κ : ℂ) * turn (k * c)) * Complex.I_sq

end whole

#print axioms classical
#print axioms turn_cont'
#print axioms turn_slope
#print axioms adds_to_nothing
#print axioms turned_small
#print axioms turned_slope
#print axioms slope_part
#print axioms part_cont
#print axioms part_steps
#print axioms moves
#print axioms pull_real
#print axioms one_law_inside
#print axioms story
#print axioms from_size
#print axioms same_weight
#print axioms falls
#print axioms last
#print axioms waves
end Insidehole
