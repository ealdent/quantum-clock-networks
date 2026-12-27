import Paths
import Shared

/- Waves with a fixed amplitude, and matter that turns with one time for all
   amplitudes. -/
namespace Fixed
open Filter Topology Complex MeasureTheory Packet Paths Shared

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The state f with a phase t + g U that depends on the amplitude x of the waves,
    and with matter of energy H turned by the time r. The sign ε is 1 for a
    universe that grows and -1 for one that contracts. -/
noncomputable def dress (U : Shape n → ℝ) (H : V →L[ℂ] V) (ε t g r : ℝ) (f : Shape n → V) (x : Shape n) : V :=
  exp (-(I * ε * (t + g * U x : ℝ))) • turn H (ε * r) (f x)

theorem phase_one (ε a : ℝ) : ‖exp (-(I * ε * (a : ℝ)))‖ = 1 := by
  rw [show -(I * (ε : ℂ) * (a : ℂ)) = ((-(ε * a) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

variable {U : Shape n → ℝ} {H : V →L[ℂ] V}

/-- It has the same size at each amplitude. -/
theorem norm_dress [CompleteSpace V] (sa : (H : V →ₗ[ℂ] V).IsSymmetric) (ε t g r : ℝ) (f : Shape n → V) (x : Shape n) : ‖dress U H ε t g r f x‖ = ‖f x‖ := by
  rw [dress, norm_smul, phase_one, one_mul, norm_turn sa]

theorem dress_zero (ε t g r : ℝ) {f : Shape n → V} {x : Shape n} (h : f x = 0) : dress U H ε t g r f x = 0 := by
  rw [dress, h, map_zero, smul_zero]

/-- Smooth complex factors keep a state smooth. -/
theorem factor {m : ℕ} {c : Shape n → ℂ} {f : Shape n → V} (hc : ContDiff ℝ m c) (hf : ContDiff ℝ m f) : ContDiff ℝ m fun x => c x • f x :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := V)).isBoundedBilinearMap.contDiff.comp₂ hc hf

theorem dress_smooth {m : ℕ} (hU : ContDiff ℝ m U) (ε t g r : ℝ) {f : Shape n → V} (hf : ContDiff ℝ m f) : ContDiff ℝ m (dress U H ε t g r f) := by
  have a : ContDiff ℝ m fun x => exp (-(I * ε * (t + g * U x : ℝ))) :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul hU)))).neg).cexp
  exact factor a (((turn H (ε * r)).restrictScalars ℝ).contDiff.comp hf)

/-- The rate of change of the energy U in the direction e. -/
noncomputable def tilt (U : Shape n → ℝ) (e x : Shape n) : ℝ := fderiv ℝ U x e

theorem along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Shape n → W} (hf : ContDiff ℝ 1 f) (e x : Shape n) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have a : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have b : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact (hf.differentiable le_rfl x).hasFDerivAt
  exact b.comp_hasDerivAt 0 a

/-- The derivative of a dressed state is the dressed `slope`. -/
noncomputable def slope (U : Shape n → ℝ) (ε g : ℝ) (e : Shape n) (f : Shape n → V) (x : Shape n) : V := dir e f x - (I * ε * g * tilt U e x) • f x

theorem dir_dress (hU : ContDiff ℝ 1 U) (ε t g r : ℝ) {f : Shape n → V} (hf : ContDiff ℝ 1 f) (e : Shape n) :
    dir e (dress U H ε t g r f) = dress U H ε t g r (slope U ε g e f) := by
  funext x
  have d1 := along (dress_smooth (m := 1) (H := H) (by exact_mod_cast hU) ε t g r (by exact_mod_cast hf)) e x
  have dU := along hU e x
  have df := along hf e x
  have p : HasDerivAt (fun s : ℝ => exp (-(I * ε * (t + g * U (x + s • e) : ℝ)))) (exp (-(I * ε * (t + g * U x : ℝ))) * -(I * ε * (g * tilt U e x : ℝ))) 0 := by
    have a : HasDerivAt (fun s : ℝ => -(I * ε * (t + g * U (x + s • e) : ℝ))) (-(I * ε * (g * tilt U e x : ℝ))) 0 :=
      (((dU.const_mul g).const_add t).ofReal_comp.const_mul (I * ε)).neg
    simpa only [zero_smul, add_zero] using a.cexp
  have q := applied (hasDerivAt_const (0 : ℝ) (turn H (ε * r))) df
  have d2 := p.smul q
  have u := HasDerivAt.unique d1 d2
  simp only [zero_smul, add_zero] at u
  show fderiv ℝ (dress U H ε t g r f) x e = _
  rw [u]
  simp only [dress, slope, dir, ContinuousLinearMap.zero_apply, zero_add, map_sub, map_smul]
  push_cast
  module

/-- The three parts of the kinetic energy of a dressed state. -/
noncomputable def side (U : Shape n → ℝ) (φ : Shape n → V) (x : Shape n) : V := ∑ j, (dir (axis j) (fun x => (tilt U (axis j) x : ℂ) • φ x) x + (tilt U (axis j) x : ℂ) • dir (axis j) φ x)
noncomputable def steep (U : Shape n → ℝ) (φ : Shape n → V) (x : Shape n) : V := ∑ j, ((tilt U (axis j) x : ℂ) ^ 2) • φ x
noncomputable def inside (U : Shape n → ℝ) (ε g : ℝ) (φ : Shape n → V) (x : Shape n) : V := kin φ x + (I * ε * g) • side U φ x + ((g : ℂ) ^ 2) • steep U φ x

theorem tilt_smooth (hU : ContDiff ℝ 2 U) (e : Shape n) : ContDiff ℝ 1 (tilt U e) := (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem tilted (hU : ContDiff ℝ 2 U) {φ : Shape n → V} (hφ : ContDiff ℝ 1 φ) (e : Shape n) : ContDiff ℝ 1 fun x => (tilt U e x : ℂ) • φ x :=
  factor (m := 1) (ofRealCLM.contDiff.comp (tilt_smooth hU e)) hφ

/-- **The kinetic energy of a dressed state.** It grows like the square of the
    phase g, since the phase is steep in the amplitude. -/
theorem kin_dress (hU : ContDiff ℝ 2 U) {ε : ℝ} (hε : ε * ε = 1) (t g r : ℝ) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) :
    kin (dress U H ε t g r φ) = dress U H ε t g r (inside U ε g φ) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have s1 : ∀ e, ContDiff ℝ 1 (slope U ε g e φ) := fun e => by
    have : slope U ε g e φ = fun x => dir e φ x - (I * ε * g) • ((tilt U e x : ℂ) • φ x) := by funext x; simp only [slope]; rw [smul_smul]
    rw [this]
    exact (dir_smooth hφ e).sub ((tilted hU hφ1 e).const_smul (I * ε * g))
  have two : ∀ e, slope U ε g e (slope U ε g e φ) = fun x => dir e (dir e φ) x - (I * ε * g) • (dir e (fun x => (tilt U e x : ℂ) • φ x) x + (tilt U e x : ℂ) • dir e φ x) - ((g : ℂ) ^ 2) • (((tilt U e x : ℂ) ^ 2) • φ x) := fun e => by
    funext x
    have d : dir e (slope U ε g e φ) x = dir e (dir e φ) x - (I * ε * g) • dir e (fun x => (tilt U e x : ℂ) • φ x) x := by
      have d1 := along (s1 e) e x
      have d2 := (along (dir_smooth hφ e) e x).sub ((along (tilted hU hφ1 e) e x).const_smul (I * ε * g))
      refine (HasDerivAt.unique d1 (d2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)))
      simp only [slope, Pi.sub_apply, Pi.smul_apply]; rw [smul_smul]
    have ee : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
    show dir e (slope U ε g e φ) x - (I * ε * g * tilt U e x) • slope U ε g e φ x = _
    rw [d]
    simp only [slope]
    have : (I * ε * g * tilt U e x) * (I * ε * g * tilt U e x) = -((g : ℂ) ^ 2 * (tilt U e x : ℂ) ^ 2) := by linear_combination (I ^ 2 * g ^ 2 * (tilt U e x : ℂ) ^ 2) * ee + (g ^ 2 * (tilt U e x : ℂ) ^ 2) * I_sq
    linear_combination (norm := module) this • φ x
  funext x
  have e1 : ∀ j, dir (axis j) (dir (axis j) (dress U H ε t g r φ)) x = dress U H ε t g r (slope U ε g (axis j) (slope U ε g (axis j) φ)) x := fun j => by
    rw [dir_dress hU1 ε t g r hφ1, dir_dress hU1 ε t g r (s1 _)]
  simp only [kin, e1, dress]
  rw [← Finset.smul_sum, ← map_sum, ← smul_neg, ← map_neg]
  congr 2
  simp only [two, inside, side, steep, kin]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  abel

theorem side_cont (hU : ContDiff ℝ 2 U) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) : Continuous (side U φ) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  exact continuous_finset_sum _ fun j _ => (dir_cont (tilted hU hφ1 (axis j)) (axis j)).add
    ((continuous_ofReal.comp (tilt_smooth hU _).continuous).smul (dir_cont hφ1 _))

theorem steep_cont (hU : ContDiff ℝ 2 U) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) : Continuous (steep U φ) :=
  continuous_finset_sum _ fun j _ => ((continuous_ofReal.comp (tilt_smooth hU (axis j)).continuous).pow 2).smul hφ.continuous

/-- Nothing appears where φ and what is near it vanish. -/
theorem dir_out {f : Shape n → V} {x : Shape n} (h : x ∉ tsupport f) (e : Shape n) : dir e f x = 0 ∧ x ∉ tsupport (dir e f) := by
  have a : ∀ y, y ∉ tsupport f → fderiv ℝ f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun k => hy (tsupport_fderiv_subset ℝ k)
  have s1 : tsupport (dir e f) ⊆ tsupport f := closure_minimal (fun y hy => by
    by_contra n; exact hy (by simp [dir, a y n])) (isClosed_tsupport f)
  exact ⟨by simp [dir, a x h], fun k => h (s1 k)⟩

theorem inside_out {φ : Shape n → V} {x : Shape n} (h : x ∉ tsupport φ) (ε g : ℝ) : inside U ε g φ x = 0 := by
  have z : φ x = 0 := image_eq_zero_of_notMem_tsupport h
  have k : kin φ x = 0 := by
    simp only [kin]; rw [neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ => (dir_out (dir_out h _).2 _).1
  have s : side U φ x = 0 := Finset.sum_eq_zero fun j _ => by
    have t : x ∉ tsupport fun x => (tilt U (axis j) x : ℂ) • φ x := fun k => h (closure_mono (fun y hy => by
      rw [Function.mem_support] at hy ⊢; intro z; exact hy (by simp only [z, smul_zero])) k)
    rw [(dir_out t _).1, (dir_out h _).1, smul_zero, add_zero]
  simp only [inside, k, s, steep, z, smul_zero, Finset.sum_const_zero, add_zero]

/-- **The kinetic energy grows at most like (1 + |g|)².** -/
theorem kin_size [CompleteSpace V] (sa : (H : V →ₗ[ℂ] V).IsSymmetric) (hU : ContDiff ℝ 2 U) {ε : ℝ} (hε : ε * ε = 1) {φ : Shape n → V} (hφ : ContDiff ℝ 2 φ) (cφ : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t g r : ℝ, ‖pack (kin (dress U H ε t g r φ))‖ ≤ K * (1 + |g|) ^ 2 := by
  obtain ⟨a, ha⟩ := cφ.exists_bound_of_continuousOn (kin_cont hφ).continuousOn
  obtain ⟨b, hb⟩ := cφ.exists_bound_of_continuousOn (side_cont hU hφ).continuousOn
  obtain ⟨c, hc⟩ := cφ.exists_bound_of_continuousOn (steep_cont hU hφ).continuousOn
  let M := |a| + |b| + |c|
  have M0 : 0 ≤ M := by positivity
  refine ⟨M * Real.sqrt (volume.real (tsupport φ)), by positivity, fun t g r => ?_⟩
  have ds := dress_smooth (H := H) (m := 2) hU ε t g r hφ
  have dc : HasCompactSupport (dress U H ε t g r φ) := bounded cφ fun x hx => dress_zero _ _ _ _ (image_eq_zero_of_notMem_tsupport hx)
  have at' : ∀ x, pack (kin (dress U H ε t g r φ)) x = dress U H ε t g r (inside U ε g φ) x := fun x => by
    rw [pack_at (kin_cont ds) (kin_bounded dc), kin_dress hU hε t g r hφ]
  have out : ∀ x, x ∉ tsupport φ → pack (kin (dress U H ε t g r φ)) x = 0 := fun x hx => by rw [at']; exact dress_zero _ _ _ _ (inside_out hx ε g)
  refine (norm_small cφ (ε := M * (1 + |g|) ^ 2) (by positivity) (fun x => ?_) out).trans (le_of_eq (by ring))
  by_cases hx : x ∈ tsupport φ
  · rw [at', norm_dress sa]
    have n1 : ‖(I * ε * g : ℂ)‖ = |g| := by rw [norm_mul, norm_sign hε, one_mul, norm_real, Real.norm_eq_abs]
    have n2 : ‖((g : ℂ) ^ 2)‖ = |g| ^ 2 := by rw [norm_pow, norm_real, Real.norm_eq_abs]
    have g0 := abs_nonneg g
    calc ‖inside U ε g φ x‖ ≤ ‖kin φ x‖ + ‖(I * ε * g : ℂ) • side U φ x‖ + ‖((g : ℂ) ^ 2) • steep U φ x‖ := norm_add₃_le
      _ ≤ |a| + |g| * |b| + |g| ^ 2 * |c| := by
          rw [norm_smul, norm_smul, n1, n2]
          exact add_le_add (add_le_add ((ha x hx).trans (le_abs_self a)) (mul_le_mul_of_nonneg_left ((hb x hx).trans (le_abs_self b)) g0))
            (mul_le_mul_of_nonneg_left ((hc x hx).trans (le_abs_self c)) (by positivity))
      _ ≤ M * (1 + |g|) ^ 2 := by
          have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c
          simp only [M]
          nlinarith [mul_nonneg g0 (abs_nonneg a), mul_nonneg g0 (abs_nonneg b), mul_nonneg g0 (abs_nonneg c), mul_nonneg (sq_nonneg |g|) (abs_nonneg a), mul_nonneg (sq_nonneg |g|) (abs_nonneg b)]
  · rw [out x hx, norm_zero]; positivity

#print axioms norm_dress
#print axioms dir_dress
#print axioms kin_dress
#print axioms kin_size
end Fixed
