import Anyorders

/- **The packet as a wave one looks with, for any metric.**

**What is proved.** The packet along a history has all the slopes that the equation without time asks for (`tests`). Along the history it and its slopes change continuously, so that one may take the slope of the answer under the integral (`looks`). -/
namespace Anyevolution
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The neighbourhood of a history with the radius `R`. -/
def tube (T R : ℝ) (q₀ : ℝ → ι → ℝ) : Set (ι → ℝ) := (fun z : ℝ × (ι → ℝ) => q₀ z.1 + z.2) '' (Icc 0 T ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)

/-- The width of the packet as one looks with it. -/
noncomputable def bar (M : ι → ι → ℂ) (i j : ι) : ℂ := (starRingEnd ℂ) (M i j)

theorem in_tube {T R : ℝ} {q₀ : ℝ → ι → ℝ} {s : ℝ} (hs : s ∈ Icc 0 T) {q : ι → ℝ} (h : far (q - q₀ s) ≤ R ^ 2) : q ∈ tube T R q₀ :=
  ⟨(s, q - q₀ s), ⟨hs, by
    rw [mem_closedBall_zero_iff]
    exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)⟩, by simp⟩

theorem cuts_out {T R : ℝ} (R0 : 0 < R) {q₀ : ℝ → ι → ℝ} {s : ℝ} (hs : s ∈ Icc 0 T) {q : ι → ℝ} (h : q ∉ tube T R q₀) : cut R (far (q - q₀ s)) = 0 ∧ cut₁ R (far (q - q₀ s)) = 0 ∧ cut₂ R (far (q - q₀ s)) = 0 :=
  cut_far R0 (not_lt.mp fun h' => h (in_tube hs h'.le))

omit [Fintype ι] in
/-- What changes continuously along the history does so at every place. -/
theorem first {X : Type*} [TopologicalSpace X] {T : ℝ} {f : ℝ → X} (h : ContinuousOn f (Icc 0 T)) : ContinuousOn (fun z : ℝ × (ι → ℝ) => f z.1) (Icc 0 T ×ˢ univ) := h.comp continuousOn_fst fun _ hz => hz.1

theorem wave'_all (K R : ℝ) : Continuous fun z : ℂ × ℂ × ℝ × ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ι → ℂ) × (ι → ℝ) =>
    wave' K R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2 := by
  have := cut_cont R
  have := cut₁_cont R
  unfold wave' turns phase bend far
  fun_prop

section
variable [DecidableEq ι]

theorem mixed_cont (K R : ℝ) (i j : ι) : Continuous fun z : ℂ × ℝ × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => mixed K R z.1 z.2.1 z.2.2.1 z.2.2.2.1 i j z.2.2.2.2 := by
  have := cut_cont R
  have := cut₁_cont R
  have := cut₂_cont R
  unfold mixed mix side pace phase bend far
  fun_prop

theorem hill_cont' {V : (ι → ℝ) → ℝ} (o : ContDiff ℝ 1 V) (i : ι) : Continuous fun q => hill V q i := (o.continuous_fderiv le_rfl).clm_apply continuous_const

/-- The slope of the packet, as one looks with it, along the history. -/
noncomputable def moves' (L : Law ι W) (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) : ℂ :=
  wave' K R ((starRingEnd ℂ) (c s)) (-(1 / 2) * trace L (q₀ s) (fun i => (p s i : ℂ)) (bar (M s))) (A s) (∑ i, p s i * speed L (p s) (q₀ s) i - 1 / 2 * ham L (p s) (q₀ s)) (p s) (fun i => -(1 / 2) * hill (ham L (p s)) (q₀ s) i) (speed L (p s) (q₀ s))
    (bar (M s)) (widens L (p s) (q₀ s) (bar (M s))) (q - q₀ s)
/-- Its second slope in the directions `i` and `j`. -/
noncomputable def packetₘ (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (i j : ι) (s : ℝ) (q : ι → ℝ) : ℂ := mixed K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i j (q - q₀ s)

/-- What a history is doing changes continuously. -/
theorem doing {L : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ContinuousOn (fun s => ((q₀ s, p s, bar (M s)) : Now ι)) (Icc 0 T) ∧ ContinuousOn (fun s => (starRingEnd ℂ) (c s)) (Icc 0 T) ∧ ContinuousOn A (Icc 0 T) :=
  ⟨y.cont.prodMk (y.cont_p.prodMk (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun s hs => (Complex.continuous_conj.continuousAt.comp (g.width s hs i j).continuousAt).continuousWithinAt)),
    fun s hs => (Complex.continuous_conj.continuousAt.comp (g.number s hs).continuousAt).continuousWithinAt, fun s hs => (g.phase s hs).continuousAt.continuousWithinAt⟩

omit [Fintype ι] [DecidableEq ι] in
theorem swap_cont {f : (ι → ℝ) → (ι → ℝ) → ℝ} (h : Continuous fun z : (ι → ℝ) × (ι → ℝ) => f z.1 z.2) : Continuous fun z : (ι → ℝ) × (ι → ℝ) => f z.2 z.1 := h.comp continuous_swap

omit [DecidableEq ι] in
/-- The slope in the place of something smooth in the place and the momentum is smooth. -/
theorem slope_both {f : (ι → ℝ) → (ι → ℝ) → ℝ} (h : ContDiff ℝ 2 fun z : (ι → ℝ) × (ι → ℝ) => f z.1 z.2) : ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (f z.2) z.1 :=
  ContDiff.fderiv (f := fun (z : (ι → ℝ) × (ι → ℝ)) q => f z.2 q) (m := 2) (n := 1) (h.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)) contDiff_fst one_add_one_eq_two.le

omit [DecidableEq ι] in
theorem bend_both {f : (ι → ℝ) → (ι → ℝ) → ℝ} (h : ContDiff ℝ 2 fun z : (ι → ℝ) × (ι → ℝ) => f z.1 z.2) : Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fderiv ℝ (f z.2)) z.1 := by
  have a : ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (f z.1) z.2 := (slope_both h).comp (contDiff_snd.prodMk contDiff_fst)
  exact (ContDiff.fderiv (f := fun (z : (ι → ℝ) × (ι → ℝ)) q => fderiv ℝ (f z.2) q) (m := 1) (n := 0) (a.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)) contDiff_fst (zero_add 1).le).continuous

omit [DecidableEq ι] in
theorem ham_both {L : Law ι W} {n : ℕ} (o : L.Smooth n) : ContDiff ℝ 2 fun z : (ι → ℝ) × (ι → ℝ) => ham L z.1 z.2 := by
  have le2 : ((2 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ n + 3)
  have og : ∀ i j, ContDiff ℝ 2 fun q => L.metric q i j := fun i j => (o.metric i j).of_le le2
  have ob : ∀ i, ContDiff ℝ 2 fun q => L.shift q i := fun i => (o.shift i).of_le le2
  have oV : ContDiff ℝ 2 L.V := o.V.of_le le2
  have m : ∀ i, ContDiff ℝ 2 fun z : (ι → ℝ) × (ι → ℝ) => z.1 i := fun i => by fun_prop
  unfold ham
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => (((og i j).comp contDiff_snd).mul (m i)).mul (m j)).add (contDiff_const.mul (ContDiff.sum fun i _ => ((ob i).comp contDiff_snd).mul (m i)))).add (oV.comp contDiff_snd)

omit [DecidableEq ι] in
theorem speed_both {L : Law ι W} {n : ℕ} (o : L.Smooth n) (i : ι) : ContDiff ℝ 2 fun z : (ι → ℝ) × (ι → ℝ) => speed L z.1 z.2 i := by
  have le2 : ((2 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ n + 3)
  have og : ∀ i j, ContDiff ℝ 2 fun q => L.metric q i j := fun i j => (o.metric i j).of_le le2
  have ob : ∀ i, ContDiff ℝ 2 fun q => L.shift q i := fun i => (o.shift i).of_le le2
  have m : ∀ i, ContDiff ℝ 2 fun z : (ι → ℝ) × (ι → ℝ) => z.1 i := fun i => by fun_prop
  unfold speed
  exact (ContDiff.sum fun j _ => ((og i j).comp contDiff_snd).mul (m j)).add ((ob i).comp contDiff_snd)

theorem bowl_both {f : (ι → ℝ) → (ι → ℝ) → ℝ} (h : Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fderiv ℝ (f z.2)) z.1) (i j : ι) : Continuous fun z : (ι → ℝ) × (ι → ℝ) => bowl (f z.2) z.1 i j := by
  have h₁ : ∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fderiv ℝ (f z.2)) z.1 (along i) := fun i => h.clm_apply continuous_const
  have h₂ : ∀ i j, Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fderiv ℝ (f z.2)) z.1 (along i) (along j) := fun i j => (h₁ i).clm_apply continuous_const
  simp only [bowl]
  exact continuous_const.mul ((h₂ i j).add (h₂ j i))

/-- The slopes of the coefficients change continuously with the place and the momentum. -/
theorem slopes_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) :
    (Continuous fun z : (ι → ℝ) × (ι → ℝ) => ham L z.2 z.1) ∧ (∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => speed L z.2 z.1 i) ∧ (∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => hill (ham L z.2) z.1 i)
      ∧ (∀ i k, Continuous fun z : (ι → ℝ) × (ι → ℝ) => shear L z.2 z.1 i k) ∧ ∀ i j, Continuous fun z : (ι → ℝ) × (ι → ℝ) => bowl (ham L z.2) z.1 i j := by
  have h : Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fderiv ℝ (ham L z.2)) z.1 := bend_both (f := ham L) (ham_both o)
  have h₀ : Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (ham L z.2) z.1 := (slope_both (f := ham L) (ham_both o)).continuous
  have h₃ : ∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (fun q => speed L z.2 q i) z.1 := fun i => (slope_both (f := fun p q => speed L p q i) (speed_both o i)).continuous
  have h₄ : Continuous fun z : (ι → ℝ) × (ι → ℝ) => ham L z.2 z.1 := swap_cont (f := ham L) (ham_both o).continuous
  have h₅ : ∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => speed L z.2 z.1 i := fun i => swap_cont (f := fun p q => speed L p q i) (speed_both o i).continuous
  have h₆ : ∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => hill (ham L z.2) z.1 i := fun i => h₀.clm_apply continuous_const
  have h₇ : ∀ i k, Continuous fun z : (ι → ℝ) × (ι → ℝ) => shear L z.2 z.1 i k := fun i k => (h₃ i).clm_apply continuous_const
  exact ⟨h₄, h₅, h₆, h₇, fun i j => bowl_both h i j⟩

/-- The packet at one moment can be put into the equation without time. -/
theorem tests {L : Law ι W} {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Test (tube T R q₀) (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i => packet₁ K R q₀ p M c A i s) (fun i j => packetₘ K R q₀ p M c A i j s) := by
  have even : ∀ i j, bar (M s) i j = bar (M s) j i := fun i j => by rw [bar, bar, g.even s i j]
  have all : Continuous fun q : ι → ℝ => ((starRingEnd ℂ) (c s), A s, p s, bar (M s), q - q₀ s) := by fun_prop
  refine ⟨packet_cont K R q₀ p M c A s, fun i => (wave₁_cont K R i).comp all, fun i j => (mixed_cont K R i j).comp all, fun q hq => ?_, fun i q hq => ?_, fun i j q hq => ?_, fun i => ?_, fun i j => wave₁_mixed K R _ even (q₀ s) i j⟩
  · rw [mirror, wave, (cuts_out R0 hs hq).1]; simp
  · obtain ⟨z, z₁, -⟩ := cuts_out R0 hs hq
    simp [packet₁, wave₁, side, z, z₁]
  · obtain ⟨z, z₁, z₂⟩ := cuts_out R0 hs hq
    simp [packetₘ, mixed, mix, side, z, z₁, z₂]
  · have := wave_side K R ((starRingEnd ℂ) (c s)) (A := A s) (p := p s) even (q₀ s) i
    simp only [mirror]
    exact this

/-- The slope of the packet along the history changes continuously. -/
theorem moves'_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (K R : ℝ) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ContinuousOn (uncurry (moves' L K R q₀ p M c A)) (Icc 0 T ×ˢ univ) := by
  obtain ⟨d, cc, cA⟩ := doing y g
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := slopes_cont o
  have qp : ContinuousOn (fun s => (q₀ s, p s)) (Icc 0 T) := y.cont.prodMk y.cont_p
  have cN : ContinuousOn (fun s => bar (M s)) (Icc 0 T) := (continuous_snd.comp continuous_snd).comp_continuousOn d
  have cN' : ∀ i j, ContinuousOn (fun s => bar (M s) i j) (Icc 0 T) := fun i j => continuousOn_pi.mp (continuousOn_pi.mp cN i) j
  have cp : ∀ i, ContinuousOn (fun s => p s i) (Icc 0 T) := fun i => (continuous_apply i).comp_continuousOn y.cont_p
  have pull : ∀ {f : (ι → ℝ) × (ι → ℝ) → ℝ}, Continuous f → ContinuousOn (fun s => f (q₀ s, p s)) (Icc 0 T) := fun h => h.comp_continuousOn qp
  have r : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → ContinuousOn (fun s => (f s : ℂ)) (Icc 0 T) := fun h => Complex.continuous_ofReal.comp_continuousOn h
  have cG : ∀ i j, ContinuousOn (fun s => L.metric (q₀ s) i j) (Icc 0 T) := fun i j => (o.metric i j).continuous.comp_continuousOn y.cont
  have a₁ : ContinuousOn (fun s => -(1 / 2) * trace L (q₀ s) (fun i => (p s i : ℂ)) (bar (M s))) (Icc 0 T) := by
    unfold trace
    exact continuousOn_const.mul (((continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => (r (cG i j)).mul (cN' i j)).add
      (continuousOn_finset_sum _ fun i _ => (r ((o.first i).continuous.comp_continuousOn y.cont)).mul (r (cp i)))).add (continuousOn_const.mul (r (o.fade.continuous.comp_continuousOn y.cont))))
  have a₂ : ContinuousOn (fun s => ∑ i, p s i * speed L (p s) (q₀ s) i - 1 / 2 * ham L (p s) (q₀ s)) (Icc 0 T) := (continuousOn_finset_sum _ fun i _ => (cp i).mul (pull (s₂ i))).sub (continuousOn_const.mul (pull s₁))
  have a₃ : ContinuousOn (fun s => fun i => -(1 / 2) * hill (ham L (p s)) (q₀ s) i) (Icc 0 T) := continuousOn_pi.mpr fun i => continuousOn_const.mul (pull (s₃ i))
  have a₄ : ContinuousOn (fun s => speed L (p s) (q₀ s)) (Icc 0 T) := continuousOn_pi.mpr fun i => pull (s₂ i)
  have a₅ : ContinuousOn (fun s => widens L (p s) (q₀ s) (bar (M s))) (Icc 0 T) := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => by
    unfold widens
    exact (((r (pull (s₅ i j))).neg.sub (continuousOn_finset_sum _ fun k _ => (r (pull (s₄ k i))).mul (cN' k j))).sub (continuousOn_finset_sum _ fun k _ => (cN' i k).mul (r (pull (s₄ k j))))).sub
      (continuousOn_finset_sum _ fun k _ => continuousOn_finset_sum _ fun l _ => ((cN' i k).mul (r (cG k l))).mul (cN' l j))
  have cx : ContinuousOn (fun z : ℝ × (ι → ℝ) => z.2 - q₀ z.1) (Icc 0 T ×ˢ univ) := continuousOn_snd.sub (first y.cont)
  have all := (first (ι := ι) cc).prodMk ((first a₁).prodMk ((first cA).prodMk ((first a₂).prodMk ((first y.cont_p).prodMk ((first a₃).prodMk ((first a₄).prodMk ((first cN).prodMk ((first a₅).prodMk cx))))))))
  exact (wave'_all K R).comp_continuousOn all

/-- **The packet is a good wave to look with.** -/
theorem looks {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    Look T (tube T R q₀) along (fun s q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (moves' L K R q₀ p M c A) (packet₁ K R q₀ p M c A) fun i => packetₘ K R q₀ p M c A i i := by
  obtain ⟨d, cc, cA⟩ := doing y g
  have cN : ContinuousOn (fun s => bar (M s)) (Icc 0 T) := (continuous_snd.comp continuous_snd).comp_continuousOn d
  have cx : ContinuousOn (fun z : ℝ × (ι → ℝ) => z.2 - q₀ z.1) (Icc 0 T ×ˢ univ) := continuousOn_snd.sub (first y.cont)
  have all := (first cc).prodMk ((first cA).prodMk ((first y.cont_p).prodMk ((first cN).prodMk cx)))
  have t := fun s (hs : s ∈ Icc 0 T) => tests (R := R) R0 K g hs
  refine ⟨Historywave.tube y.cont, ?_, moves'_cont o K R y g, fun i => (wave₁_cont K R i).comp_continuousOn all, fun i => (mixed_cont K R i i).comp_continuousOn all, fun s hs => (t s hs).zero, fun s hs q hq => ?_, fun i s hs => (t s hs).zero₁ i, fun i s hs => (t s hs).zero₂ i i, fun s hs q => ?_, fun i s hs => (t s hs).slope i, fun i s hs => (t s hs).slope₁ i i⟩
  · simp only [mirror]
    exact (wave_cont K R).comp_continuousOn all
  · obtain ⟨z, z₁, -⟩ := cuts_out R0 hs hq
    simp [moves', wave', z, z₁]
  · simp only [mirror]
    have back : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' s → HasDerivAt (fun s => (starRingEnd ℂ) (f s)) ((starRingEnd ℂ) f') s := fun h => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
    refine wave_moves (c := fun s => (starRingEnd ℂ) (c s)) (A := A) (p := p) (N := fun s => bar (M s)) (fun i j => congrArg (starRingEnd ℂ) (g.even s i j)) ?_ (g.phase s hs) (y.pushed s hs) (fun i j => ?_) (y.goes s hs) q
    · refine (back (g.number s hs)).congr_deriv ?_
      have : (starRingEnd ℂ) (-(1 / 2 : ℂ)) = -(1 / 2) := by rw [map_neg, map_div₀, map_one, map_ofNat]
      rw [map_mul, map_mul, Complex.conj_conj, this]
      rfl
    · refine (back (g.width s hs i j)).congr_deriv ?_
      simp only [widens, bar, map_sub, map_neg, map_sum, map_mul, Complex.conj_ofReal]
end

#print axioms in_tube
#print axioms cuts_out
#print axioms first
#print axioms wave'_all
#print axioms mixed_cont
#print axioms hill_cont'
#print axioms doing
#print axioms swap_cont
#print axioms slope_both
#print axioms bend_both
#print axioms ham_both
#print axioms speed_both
#print axioms bowl_both
#print axioms slopes_cont
#print axioms tests
#print axioms moves'_cont
#print axioms looks
end Anyevolution
