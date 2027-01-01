import Runs
import Fixed

/- States that depend smoothly on the size and on the amplitudes together, and
   what may be exchanged for them. -/
namespace Smooth
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- All sizes and all amplitudes. -/
def all (n : ℕ) : Set (ℝ × Shape n) := Set.Ioi 0 ×ˢ Set.univ

theorem all_open : IsOpen (all n) := isOpen_Ioi.prod isOpen_univ

/-- Smooth in the size and the amplitudes together. -/
def Sm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : ℝ → Shape n → W) : Prop := ContDiffOn ℝ ∞ (fun p : ℝ × Shape n => F p.1 p.2) (all n)

/-- Nothing at large amplitudes, for the sizes in any range. -/
def Near {W : Type*} [Zero W] (F : ℝ → Shape n → W) : Prop := ∀ a b : ℝ, 0 < a → ∃ C : Set (Shape n), IsCompact C ∧ ∀ s ∈ Set.Icc a b, ∀ x, x ∉ C → F s x = 0

section maps
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : ℝ → Shape n → W}

theorem Sm.at_ (h : Sm F) {s : ℝ} (hs : 0 < s) (x : Shape n) : ContDiffAt ℝ ∞ (fun p : ℝ × Shape n => F p.1 p.2) (s, x) :=
  h.contDiffAt (all_open.mem_nhds ⟨hs, trivial⟩)

theorem Sm.slice (h : Sm F) {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (F s) := contDiff_iff_contDiffAt.mpr fun x =>
  (h.at_ hs x).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem Sm.two (h : Sm F) {s : ℝ} (hs : 0 < s) : ContDiff ℝ 2 (F s) := (h.slice hs).of_le (WithTop.coe_le_coe.mpr le_top)

theorem Sm.cont (h : Sm F) : ContinuousOn (fun p : ℝ × Shape n => F p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := ContDiffOn.continuousOn h

theorem Sm.diff (h : Sm F) {s : ℝ} (hs : 0 < s) (x : Shape n) : DifferentiableAt ℝ (fun p : ℝ × Shape n => F p.1 p.2) (s, x) :=
  (h.at_ hs x).differentiableAt (by simp)

theorem Sm.congr (h : Sm F) (e : ∀ s, 0 < s → ∀ x, G s x = F s x) : Sm G := ContDiffOn.congr h fun p hp => e p.1 hp.1 p.2

theorem Sm.add (h : Sm F) (g : Sm G) : Sm fun s x => F s x + G s x := ContDiffOn.add h g
theorem Sm.neg (h : Sm F) : Sm fun s x => -F s x := ContDiffOn.neg h
theorem Sm.sub (h : Sm F) (g : Sm G) : Sm fun s x => F s x - G s x := ContDiffOn.sub h g

/-- The derivative of a slice, from the whole derivative. -/
theorem slice_deriv (h : Sm F) {s : ℝ} (hs : 0 < s) (x e : Shape n) : fderiv ℝ (F s) x e = fderiv ℝ (fun p : ℝ × Shape n => F p.1 p.2) (s, x) (0, e) := by
  have a : HasFDerivAt (fun x : Shape n => (s, x)) (ContinuousLinearMap.inr ℝ ℝ (Shape n)) x := hasFDerivAt_prodMk_right s x
  have b := (h.diff hs x).hasFDerivAt.comp x a
  have c : fderiv ℝ (F s) x = (fderiv ℝ (fun p : ℝ × Shape n => F p.1 p.2) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Shape n)) := b.fderiv
  rw [c]; simp

theorem whole_smooth (h : Sm F) (v : ℝ × Shape n) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun p : ℝ × Shape n => F p.1 p.2) p v) (all n) :=
  (ContDiffOn.fderiv_of_isOpen h all_open (by simp)).clm_apply contDiffOn_const

theorem Sm.slope (h : Sm F) (e : Shape n) : Sm fun s x => fderiv ℝ (F s) x e :=
  ContDiffOn.congr (whole_smooth h (0, e)) fun p hp => slice_deriv h hp.1 p.2 e

/-- The rate of change with the size is smooth too. -/
theorem Sm.rate (h : Sm F) (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => F s x) (G s x) s) : Sm G := by
  refine ContDiffOn.congr (whole_smooth h (1, 0)) fun p hp => ?_
  have a : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : Shape n)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have b : HasFDerivAt (fun p : ℝ × Shape n => F p.1 p.2) (fderiv ℝ (fun p : ℝ × Shape n => F p.1 p.2) p) (p.1, p.2) := (h.diff hp.1 p.2).hasFDerivAt
  have c : HasDerivAt (fun s => F s p.2) (fderiv ℝ (fun p : ℝ × Shape n => F p.1 p.2) p (1, 0)) p.1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 b a
  exact (d p.1 hp.1 p.2).unique c

omit [NormedSpace ℝ W] in
theorem Near.rate [NormedSpace ℝ W] (h : Near F) (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => F s x) (G s x) s) : Near G := fun a b a0 => by
  obtain ⟨C, hC, z⟩ := h (a / 2) (b + 1) (by linarith)
  refine ⟨C, hC, fun s hs x hx => ?_⟩
  have s0 : 0 < s := a0.trans_le hs.1
  refine (d s s0 x).unique ((hasDerivAt_const s (0 : W)).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (by linarith [hs.1] : a / 2 < s) (by linarith [hs.2] : s < b + 1)] with t ht
  exact z t ht x hx

theorem Near.slope (h : Near F) (e : Shape n) : Near fun s x => fderiv ℝ (F s) x e := fun a b a0 => by
  obtain ⟨C, hC, z⟩ := h a b a0
  refine ⟨C, hC, fun s hs x hx => ?_⟩
  have : F s =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy using z s hs y hy
  show fderiv ℝ (F s) x e = 0
  rw [this.fderiv_eq]; simp

omit [NormedSpace ℝ W] in
theorem Near.add (h : Near F) (g : Near G) : Near fun s x => F s x + G s x := fun a b a0 => by
  obtain ⟨C, hC, z⟩ := h a b a0
  obtain ⟨D, hD, y⟩ := g a b a0
  exact ⟨C ∪ D, hC.union hD, fun s hs x hx => by
    show F s x + G s x = 0
    rw [z s hs x fun m => hx (Or.inl m), y s hs x fun m => hx (Or.inr m), add_zero]⟩

omit [NormedSpace ℝ W] in
/-- What vanishes where F does. -/
theorem Near.of {W' : Type*} [Zero W'] {G : ℝ → Shape n → W'} (h : Near F) (e : ∀ s x, F s x = 0 → G s x = 0) : Near G := fun a b a0 => by
  obtain ⟨C, hC, z⟩ := h a b a0
  exact ⟨C, hC, fun s hs x hx => e s x (z s hs x hx)⟩

/-- **The change with the size and the change with the amplitude can be exchanged.** -/
theorem swap (h : Sm F) (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => F s x) (G s x) s) (e : Shape n) {s₀ : ℝ} (hs : 0 < s₀) (x : Shape n) :
    HasDerivAt (fun s => fderiv ℝ (F s) x e) (fderiv ℝ (G s₀) x e) s₀ := by
  have hG := h.rate d
  have c := (hG.slope e).cont
  have line : ∀ {H : ℝ → Shape n → W}, Sm H → ∀ {s : ℝ}, 0 < s → ∀ t : ℝ, HasDerivAt (fun t : ℝ => H s (x + t • e)) (fderiv ℝ (H s) (x + t • e) e) t := fun {H} hH {s} hs t => by
    have a : HasDerivAt (fun t : ℝ => x + t • e) e t := by simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact (((hH.slice hs).differentiable (by simp)) (x + t • e)).hasFDerivAt.comp_hasDerivAt t a
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε ε0
  -- near (s₀, x) the mixed derivative moves by less than ε / 2
  have cp : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ (G p.1) (x + p.2 • e) e) (s₀, 0) := by
    have m : (s₀, x) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Shape n)) := ⟨hs, trivial⟩
    have k : ContinuousAt (fun p : ℝ × Shape n => fderiv ℝ (G p.1) p.2 e) (s₀, x) := c.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds m)
    have g : Continuous fun p : ℝ × ℝ => ((p.1, x + p.2 • e) : ℝ × Shape n) := by fun_prop
    have k' : ContinuousAt (fun p : ℝ × Shape n => fderiv ℝ (G p.1) p.2 e) ((fun p : ℝ × ℝ => ((p.1, x + p.2 • e) : ℝ × Shape n)) (s₀, 0)) := by simpa using k
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ => ((p.1, x + p.2 • e) : ℝ × Shape n)) k' g.continuousAt
  obtain ⟨η, η0, hη⟩ := Metric.continuousAt_iff.mp cp (ε / 2) (by positivity)
  have small : ∀ σ t : ℝ, |σ - s₀| < η → |t| < η → ‖fderiv ℝ (G σ) (x + t • e) e - fderiv ℝ (G s₀) (x + t • e) e‖ ≤ ε := fun σ t h1 h2 => by
    have a := hη (x := (σ, t)) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]; exact max_lt h1 h2)
    have b := hη (x := (s₀, t)) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]; exact max_lt η0 h2)
    rw [dist_eq_norm] at a b
    calc _ = ‖(fderiv ℝ (G σ) (x + t • e) e - fderiv ℝ (G s₀) (x + (0 : ℝ) • e) e) - (fderiv ℝ (G s₀) (x + t • e) e - fderiv ℝ (G s₀) (x + (0 : ℝ) • e) e)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ε := by linarith
  filter_upwards [Metric.ball_mem_nhds s₀ (lt_min η0 (by linarith : 0 < s₀ / 2))] with s hb
  rw [Metric.mem_ball, Real.dist_eq] at hb
  have ball : ∀ σ ∈ Metric.ball s₀ (min η (s₀ / 2)), 0 < σ ∧ |σ - s₀| < η := fun σ hσ => by
    rw [Metric.mem_ball, Real.dist_eq] at hσ
    have := (abs_lt.mp (hσ.trans_le (min_le_right _ _))).1
    exact ⟨by linarith, hσ.trans_le (min_le_left _ _)⟩
  have ms : s ∈ Metric.ball s₀ (min η (s₀ / 2)) := by rwa [Metric.mem_ball, Real.dist_eq]
  let r : ℝ → W := fun t => F s (x + t • e) - F s₀ (x + t • e) - (s - s₀) • G s₀ (x + t • e)
  have dr : HasDerivAt r (fderiv ℝ (F s) (x + (0 : ℝ) • e) e - fderiv ℝ (F s₀) (x + (0 : ℝ) • e) e - (s - s₀) • fderiv ℝ (G s₀) (x + (0 : ℝ) • e) e) 0 :=
    ((line h (ball s ms).1 0).sub (line h hs 0)).sub ((line hG hs 0).const_smul (s - s₀))
  have lip : ∀ t, |t| < η → ‖r t - r 0‖ ≤ ε * |s - s₀| * |t| := fun t ht => by
    -- in the size, at the fixed shift t
    have in_t : ∀ σ ∈ Metric.ball s₀ (min η (s₀ / 2)), ‖(G σ (x + t • e) - G s₀ (x + t • e)) - (G σ (x + (0 : ℝ) • e) - G s₀ (x + (0 : ℝ) • e))‖ ≤ ε * |t| := fun σ hσ => by
      have := (convex_ball (0 : ℝ) η).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => G σ (x + t • e) - G s₀ (x + t • e)) (C := ε)
        (fun u _ => ((line hG (ball σ hσ).1 u).sub (line hG hs u)).hasDerivWithinAt)
        (fun u hu => small σ u (ball σ hσ).2 (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu))
        (Metric.mem_ball_self η0) (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
      simpa only [sub_zero, Real.norm_eq_abs] using this
    let k : ℝ → W := fun σ => (F σ (x + t • e) - F σ (x + (0 : ℝ) • e)) - (σ - s₀) • (G s₀ (x + t • e) - G s₀ (x + (0 : ℝ) • e))
    have dk : ∀ σ ∈ Metric.ball s₀ (min η (s₀ / 2)), HasDerivWithinAt k ((G σ (x + t • e) - G σ (x + (0 : ℝ) • e)) - (1 : ℝ) • (G s₀ (x + t • e) - G s₀ (x + (0 : ℝ) • e))) (Metric.ball s₀ (min η (s₀ / 2))) σ := fun σ hσ =>
      (((d σ (ball σ hσ).1 _).sub (d σ (ball σ hσ).1 _)).sub (((hasDerivAt_id σ).sub_const s₀).smul_const _)).hasDerivWithinAt
    have := (convex_ball s₀ (min η (s₀ / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le dk (C := ε * |t|) (fun σ hσ => by
      refine (le_of_eq ?_).trans (in_t σ hσ)
      congr 1; rw [one_smul]; abel) (Metric.mem_ball_self (lt_min η0 (by linarith))) ms
    rw [Real.norm_eq_abs] at this
    calc ‖r t - r 0‖ = ‖k s - k s₀‖ := by congr 1; simp only [r, k, sub_self, zero_smul, sub_zero, smul_sub]; abel
      _ ≤ ε * |t| * |s - s₀| := this
      _ = _ := by ring
  have b := dr.le_of_lip' (C := ε * |s - s₀|) (by positivity) (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) η0] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [sub_zero, Real.norm_eq_abs]; exact lip t ht)
  rw [Real.norm_eq_abs]
  simpa only [zero_smul, add_zero] using b

end maps

section states
variable {F G : ℝ → Shape n → V}

theorem Sm.dir (h : Sm F) (e : Shape n) : Sm fun s => dir e (F s) := h.slope e
theorem Near.dir (h : Near F) (e : Shape n) : Near fun s => dir e (F s) := h.slope e

theorem Sm.smul {c : ℝ → Shape n → ℂ} (hc : Sm c) (h : Sm F) : Sm fun s x => c s x • F s x :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hc h

/-- A smooth factor that depends on the size, or on the amplitudes. -/
theorem size_fac {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Set.Ioi 0)) : Sm (n := n) fun s _ => ((c s : ℝ) : ℂ) :=
  ofRealCLM.contDiff.comp_contDiffOn (hc.comp contDiffOn_fst fun _ hp => hp.1)
theorem shape_fac {c : Shape n → ℝ} (hc : ContDiff ℝ ∞ c) : Sm fun _ x => ((c x : ℝ) : ℂ) :=
  (ofRealCLM.contDiff.comp (hc.comp contDiff_snd)).contDiffOn

theorem pow_fac (C p : ℝ) : ContDiffOn ℝ ∞ (fun s : ℝ => C * s ^ p) (Set.Ioi 0) := by
  have : ContDiffOn ℝ ∞ (fun s : ℝ => C * Real.exp (Real.log s * p)) (Set.Ioi 0) := fun s hs =>
    (contDiffAt_const.mul (((Real.contDiffAt_log.mpr (ne_of_gt hs)).mul contDiffAt_const).exp)).contDiffWithinAt
  exact this.congr fun s hs => by rw [Real.rpow_def_of_pos hs]

theorem Sm.kin (h : Sm F) : Sm fun s => kin (F s) := by
  have : ∀ t : Finset (Fin n), Sm fun s x => ∑ j ∈ t, Paths.dir (axis j) (Paths.dir (axis j) (F s)) x := fun t => ContDiffOn.sum fun j _ => (h.dir (axis j)).dir (axis j)
  exact (this Finset.univ).neg

theorem Near.kin (h : Near F) : Near fun s => kin (F s) := fun a b a0 => by
  obtain ⟨C, hC, z⟩ := h a b a0
  refine ⟨C, hC, fun s hs x hx => ?_⟩
  have o : x ∉ tsupport (F s) := fun k => hx ((closure_minimal (fun y hy => by
    by_contra m; exact hy (z s hs y m)) hC.isClosed) k)
  simp only [Paths.kin]; rw [neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ => (dir_out (dir_out o _).2 _).1

theorem swap_dir (h : Sm F) (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => F s x) (G s x) s) (e : Shape n) {s : ℝ} (hs : 0 < s) (x : Shape n) :
    HasDerivAt (fun s => dir e (F s) x) (dir e (G s) x) s := swap h d e hs x

theorem swap_kin (h : Sm F) (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => F s x) (G s x) s) {s : ℝ} (hs : 0 < s) (x : Shape n) :
    HasDerivAt (fun s => kin (F s) x) (kin (G s) x) s := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => swap_dir (h.dir (axis j)) (fun s hs x => swap_dir h d (axis j) hs x) (axis j) hs x
  exact this.neg

/-- **The order of two directions does not matter.** -/
theorem dir_comm {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (a b : Shape n) (x : Shape n) : dir a (dir b f) x = dir b (dir a f) x := by
  let F : ℝ → Shape n → V := fun s y => f (y + (s - 1) • b)
  let G : ℝ → Shape n → V := fun s y => dir b f (y + (s - 1) • b)
  have sF : Sm F := (hf.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × Shape n => p.2 + (p.1 - 1) • b)).contDiffOn
  have m : ∀ (y : Shape n) (s : ℝ), HasDerivAt (fun s : ℝ => y + (s - 1) • b) b s := fun y s => by
    simpa using (((hasDerivAt_id s).sub_const 1).smul_const b).const_add y
  have d : ∀ s, 0 < s → ∀ y, HasDerivAt (fun s => F s y) (G s y) s := fun s _ y =>
    ((hf.differentiable (by simp)) (y + (s - 1) • b)).hasFDerivAt.comp_hasDerivAt s (m y s)
  have k := swap_dir sF d a one_pos x
  have t : ∀ (g : Shape n → V) (s : ℝ), dir a (fun y => g (y + (s - 1) • b)) x = dir a g (x + (s - 1) • b) := fun g s => by
    simp only [dir]; rw [fderiv_comp_add_right]
  have da : ContDiff ℝ ∞ (dir a f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have l : HasDerivAt (fun s => dir a (F s) x) (dir b (dir a f) (x + (1 - 1 : ℝ) • b)) 1 := by
    have := ((da.differentiable (by simp)) (x + (1 - 1 : ℝ) • b)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) (m x 1)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun s => t f s)
  have := k.unique l
  simp only [G] at this
  rw [t (dir b f) 1] at this
  simpa using this

theorem dir_smooth_top {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (e : Shape n) : ContDiff ℝ ∞ (dir e f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The kinetic energy and a direction can be exchanged. -/
theorem dir_kin {f : Shape n → V} (hf : ContDiff ℝ ∞ f) (e : Shape n) (x : Shape n) : dir e (kin f) x = kin (dir e f) x := by
  have dd : ∀ j, ContDiff ℝ ∞ (dir (axis j) (dir (axis j) f)) := fun j => dir_smooth_top (dir_smooth_top hf _) _
  have s : ∀ t : Finset (Fin n), HasFDerivAt (fun x => ∑ j ∈ t, dir (axis j) (dir (axis j) f) x) (∑ j ∈ t, fderiv ℝ (dir (axis j) (dir (axis j) f)) x) x := fun t =>
    HasFDerivAt.fun_sum fun j _ => ((dd j).differentiable (by simp) x).hasFDerivAt
  have : fderiv ℝ (kin f) x = -∑ j, fderiv ℝ (dir (axis j) (dir (axis j) f)) x := (s Finset.univ).neg.fderiv
  show fderiv ℝ (kin f) x e = _
  rw [this]
  simp only [kin, ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  show dir e (dir (axis j) (dir (axis j) f)) x = _
  rw [dir_comm (dir_smooth_top hf _) e (axis j) x]
  congr 1
  funext y
  exact dir_comm hf e (axis j) y

end states

#print axioms swap
#print axioms Sm.rate
#print axioms dir_comm
#print axioms dir_kin
end Smooth
