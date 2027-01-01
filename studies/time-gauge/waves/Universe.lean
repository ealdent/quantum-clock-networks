import Actual
import Ours

/- **One exact time for every solution**, in a universe like ours with
   gravitational waves, and in general. -/
namespace Universe
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Equation Smooth Level Stands Undress Actual
open scoped ContDiff

section general
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {w : World n V} {C G : ℝ}
  {D : ℝ → Shape n → V →L[ℂ] V} {Ψ Ψ' : ℝ → Shape n → V} {d p m : ℝ}

/-- **Every solution of the constraint, as a whole**, comes close to waves with
    fixed amplitudes and matter that turns with one time. -/
theorem whole (T : Tame w C G) (hD : Gentle D d p) (a : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) (m3 : m ≤ 3 * w.q - 2 * w.r) :
    ∃ S B : ℝ, 1 ≤ S ∧ 0 ≤ B ∧ ∀ b, S ≤ b → ∃ φ ψ : Shape n → V, Ok φ ∧ Ok ψ ∧ ∀ t, b ≤ t →
      ‖pack (amp w Ψ t) - (pack (wave w 1 φ t) + pack (wave w (-1) ψ t))‖ ≤ B * b ^ (-((m - 1) / 2)) ∧
      ‖pack (mom w Ψ Ψ' t) - (-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t))‖ ≤ B * b ^ (-((m - 1) / 2)) :=
  Close.whole T (Equation.runs hD.smooth.cont a) (amp_smooth hΨ) (quiet T hD a hΨ m0 m1 m2) m3

/-- **The matter of every solution of the constraint follows one exact time.** -/
theorem one_time (T : Tame w C G) (hD : Gentle D d p) (a : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) (m3 : m ≤ 3 * w.q - 2 * w.r) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ S K : ℝ, 1 ≤ S ∧ 0 ≤ K ∧ ∃ θ : (V →L[ℂ] V) →L[ℂ] ℂ,
      (∀ s, S ≤ s → ∀ M, ‖Clocked.matter (pack (grow ε (amp w Ψ) (mom w Ψ Ψ') s)) M - θ (Clocked.later w.H (ε * Clock.time w.k w.q s) M)‖ ≤ K * s ^ (-((m - 1) / 2)) * ‖M‖) ∧
      (∀ M, (∀ x, 0 ≤ (inner ℂ x (M x)).re) → 0 ≤ (θ M).re) ∧
      Tendsto (fun s => ‖pack (grow ε (amp w Ψ) (mom w Ψ Ψ') s)‖ ^ 2) atTop (𝓝 (θ 1).re) :=
  Clocked.one_time T (Equation.runs hD.smooth.cont a) (amp_smooth hΨ) (quiet T hD a hΨ m0 m1 m2) m3 hε

omit [CompleteSpace V] in
/-- What else acts is symmetric between any two solutions, if D is. -/
theorem rest_sym {Φ Φ' : ℝ → Shape n → V} (hD : ContinuousOn (fun p : ℝ × Shape n => D p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (sD : ∀ s x, (D s x : V →ₗ[ℂ] V).IsSymmetric) (a : Solves w D Ψ Ψ') (b : Solves w D Φ Φ') {s : ℝ} (s0 : 0 < s) :
    inner ℂ (pack (amp w Φ s)) (pack (rest w D Ψ s)) = inner ℂ (pack (rest w D Φ s)) (pack (amp w Ψ s)) := by
  have ga := (Equation.runs hD a).good s0
  have gb := (Equation.runs hD b).good s0
  rw [inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have k : inner ℂ (D s x (amp w Φ s x)) (amp w Ψ s x) = inner ℂ (amp w Φ s x) (D s x (amp w Ψ s x)) := sD s x _ _
  rw [ga.2.1, ga.2.2.2.1, gb.2.1, gb.2.2.2.1, Equation.rest, Equation.rest, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, conj_ofReal, conj_ofReal, k]

omit [CompleteSpace V] in
/-- **What is conserved.** For any two solutions the product of the growing
    parts minus that of the shrinking parts is the same at every size. -/
theorem conserved {Φ Φ' : ℝ → Shape n → V} (hD : ContinuousOn (fun p : ℝ × Shape n => D p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ)) (sD : ∀ s x, (D s x : V →ₗ[ℂ] V).IsSymmetric) (a : Solves w D Ψ Ψ') (b : Solves w D Φ Φ') {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t) :
    Holds.share (amp w Φ) (mom w Φ Φ') (amp w Ψ) (mom w Ψ Ψ') s = Holds.share (amp w Φ) (mom w Φ Φ') (amp w Ψ) (mom w Ψ Ψ') t :=
  Close.product (Equation.runs hD a) (Equation.runs hD b) (fun _ h => rest_sym hD sD a b h) s0 t0

/-! ## Two sources that act together, and one that does not depend on the waves -/

omit [CompleteSpace V] in
theorem gentle_add {D E : ℝ → Shape n → V →L[ℂ] V} {d e p : ℝ} (hD : Gentle D d p) (hE : Gentle E e p) : Gentle (fun s x => D s x + E s x) (d + e) p := by
  have one : ∀ {F : ℝ → Shape n → V →L[ℂ] V} {c : ℝ}, Gentle F c p → ∀ {s : ℝ}, 1 ≤ s → Differentiable ℝ (F s) ∧ ∀ e, Differentiable ℝ fun x => fderiv ℝ (F s) x e := fun h s hs =>
    ⟨(h.smooth.slice (by linarith)).differentiable (by simp), fun e => (slope_top (h.smooth.slice (by linarith)) e).differentiable (by simp)⟩
  have s1 : ∀ s, 1 ≤ s → ∀ x e, fderiv ℝ (fun x => D s x + E s x) x e = fderiv ℝ (D s) x e + fderiv ℝ (E s) x e := fun s hs x e => by
    rw [show (fun x => D s x + E s x) = D s + E s from rfl, fderiv_add ((one hD hs).1 x) ((one hE hs).1 x)]; rfl
  refine ⟨hD.smooth.add hE.smooth, add_nonneg hD.d0 hE.d0, fun s hs x => ?_, fun s hs x j => ?_, fun s hs x j => ?_⟩
  · rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hD.small s hs x) (hE.small s hs x))
  · rw [add_mul, s1 s hs]; exact (norm_add_le _ _).trans (add_le_add (hD.slope s hs x j) (hE.slope s hs x j))
  · have e2 : (fun y => fderiv ℝ (fun x => D s x + E s x) y (axis j)) = (fun y => fderiv ℝ (D s) y (axis j)) + fun y => fderiv ℝ (E s) y (axis j) := funext fun y => s1 s hs y _
    rw [add_mul, e2, fderiv_add ((one hD hs).2 _ x) ((one hE hs).2 _ x)]
    exact (norm_add_le _ _).trans (add_le_add (hD.curve s hs x j) (hE.curve s hs x j))

omit [CompleteSpace V] in
theorem gentle_size {E : ℝ → V →L[ℂ] V} {d p : ℝ} (hE : ContDiffOn ℝ ∞ E (Set.Ioi 0)) (d0 : 0 ≤ d) (h : ∀ s, 1 ≤ s → ‖E s‖ ≤ d * s ^ (-p)) : Gentle (fun s (_ : Shape n) => E s) d p := by
  have z : ∀ s, 1 ≤ s → 0 ≤ d * s ^ (-p) := fun s hs => (norm_nonneg _).trans (h s hs)
  refine ⟨hE.comp contDiffOn_fst fun _ hp => hp.1, d0, fun s hs _ => h s hs, fun s hs x j => ?_, fun s hs x j => ?_⟩
  · simpa using z s hs
  · simpa using z s hs

end general

/-! ## A universe like ours -/

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {k low M m R g : ℝ} {k0 : 0 < k} {low0 : 0 ≤ low} {U : Shape n → ℝ} {hU : ContDiff ℝ 2 U} {above : ∀ x, -low ≤ U x} {κ : ι → ℝ}
  {G : ℝ → Shape n → Modes.States ι →L[ℂ] Modes.States ι} {Ψ Ψ' : ℝ → Shape n → Modes.States ι}

theorem fac {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Set.Ioi 0)) (A : W) : ContDiffOn ℝ ∞ (fun s => ((c s : ℝ) : ℂ) • A) (Set.Ioi 0) :=
  (hc.smul contDiffOn_const : ContDiffOn ℝ ∞ (fun s => c s • A) (Set.Ioi 0)).congr fun s _ => coe_smul (c s) A

/-- The momenta of the field, radiation and the effect of the waves on the
    matter are gentle. -/
theorem other_gentle (m0 : 0 < m) (hG : Gentle G g (2 / 3)) : Gentle (Ours.other m κ R G) (∑ j, 2 * |κ j| + |R| + g) (2 / 3) := by
  have mc : ∀ j, ContDiffOn ℝ ∞ (fun s => Modes.mom (κ j) s) (Set.Ioi 0) := fun j => pow_fac (κ j) (-(2 / 3))
  have sc : ∀ j, ContDiffOn ℝ ∞ (fun s => Real.sqrt (m ^ 2 + Modes.mom (κ j) s ^ 2)) (Set.Ioi 0) := fun j =>
    (contDiffOn_const.add ((mc j).pow 2)).sqrt fun s _ => by positivity
  have ec : ContDiffOn ℝ ∞ (fun s => (Modes.energy m κ s : Modes.States ι →L[ℂ] Modes.States ι)) (Set.Ioi 0) :=
    ContDiffOn.sum fun j _ => (contDiffOn_const.add (fac (mc j) _)).add (fac (sc j) _)
  refine gentle_add (gentle_size (E := fun s => Modes.energy m κ s - Modes.calm m + ((R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • 1) ((ec.sub contDiffOn_const).add (fac (pow_fac R (-(2 / 3))) _)) (by positivity) fun s h => ?_) hG
  have p := Real.rpow_nonneg (by linarith : 0 ≤ s) (-(2 / 3))
  have o : ‖(1 : Modes.States ι →L[ℂ] Modes.States ι)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have r : ‖((R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • (1 : Modes.States ι →L[ℂ] Modes.States ι)‖ ≤ |R| * s ^ (-(2 / 3) : ℝ) := by
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg p]
    exact mul_le_of_le_one_right (by positivity) o
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (Modes.near_calm m0.le κ h) r)

/-- **Every solution, as a whole.** From some size b on, a solution differs from
    waves with fixed amplitudes and matter that turns with the time log s / (2k)
    by no more than B b^(-1/3). -/
theorem ours_whole (m0 : 0 < m) (hG : Gentle G g (2 / 3)) {C L : ℝ} (T : Tame (Ours.ours (ι := ι) M m k0 low0 hU above) C L) (a : Solves (Ours.ours (ι := ι) M m k0 low0 hU above) (Ours.other m κ R G) Ψ Ψ') (hΨ : Sm Ψ) :
    let w := Ours.ours (ι := ι) M m k0 low0 hU above
    ∃ S B : ℝ, 1 ≤ S ∧ 0 ≤ B ∧ ∀ b, S ≤ b → ∃ φ ψ : Shape n → Modes.States ι, Ok φ ∧ Ok ψ ∧ ∀ t, b ≤ t →
      ‖pack (amp w Ψ t) - (pack (wave w 1 φ t) + pack (wave w (-1) ψ t))‖ ≤ B * b ^ (-(1 / 3) : ℝ) ∧
      ‖pack (mom w Ψ Ψ' t) - (-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t))‖ ≤ B * b ^ (-(1 / 3) : ℝ) := by
  have := whole (m := 5 / 3) T (other_gentle m0 hG) a hΨ (by norm_num) (by simp only [Ours.ours]; norm_num) (by simp only [Ours.ours]; norm_num) (by simp only [Ours.ours]; norm_num)
  simpa only [show -((5 / 3 - 1) / 2 : ℝ) = -(1 / 3) by norm_num] using this

/-- A constant energy does not change what a time does to the quantities. -/
theorem later_shift (H A : Modes.States ι →L[ℂ] Modes.States ι) (M τ : ℝ) : Clocked.later (H + ((M : ℝ) : ℂ) • 1) τ A = Clocked.later H τ A := by
  ext1 u
  have e : exp (-(I * (M * -τ : ℝ))) * exp (-(I * (M * τ : ℝ))) = 1 := by rw [← exp_add, ← exp_zero]; congr 1; push_cast; ring
  simp only [Clocked.later, ContinuousLinearMap.mul_apply]
  rw [Ours.turn_shift, Ours.turn_shift, map_smul, map_smul, smul_smul, e, one_smul]

/-- The share of a pair after the time τ. -/
theorem share_later (m τ : ℝ) (j : ι) : Clocked.later (Modes.calm m) τ (Modes.share j) = ((Real.cos (2 * m * τ) : ℝ) : ℂ) • Modes.share j + ((Real.sin (2 * m * τ) : ℝ) : ℂ) • Modes.flow j := by
  let A := Clocked.later (Modes.calm m) τ (Modes.share j) - (((Real.cos (2 * m * τ) : ℝ) : ℂ) • Modes.share j + ((Real.sin (2 * m * τ) : ℝ) : ℂ) • Modes.flow j)
  have sym : ∀ {B : Modes.States ι →L[ℂ] Modes.States ι}, (B : Modes.States ι →ₗ[ℂ] Modes.States ι).IsSymmetric → ∀ u, inner ℂ u (B u) = ((Modes.mean B u : ℝ) : ℂ) := fun {B} h u => by
    have : (starRingEnd ℂ) (inner ℂ u (B u)) = inner ℂ u (B u) := by rw [inner_conj_symm]; exact h u u
    exact (conj_eq_iff_re.mp this).symm
  have z : ∀ u, inner ℂ (A u) u = 0 := fun u => by
    have h : inner ℂ u (A u) = 0 := by
      have k : inner ℂ u (Clocked.later (Modes.calm m) τ (Modes.share j) u) = ((Modes.mean (Modes.share j) (turn (Modes.calm m) τ u) : ℝ) : ℂ) := by
        rw [← sym (Modes.share_sym j), Clocked.turn_inner (Modes.calm_sym m)]; rfl
      simp only [A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      rw [inner_sub_right, k, inner_add_right, inner_smul_right, inner_smul_right, sym (Modes.share_sym j), sym (Modes.flow_sym j), Modes.swing]
      push_cast; ring
    rw [← inner_conj_symm, h, map_zero]
  have : (A : Modes.States ι →ₗ[ℂ] Modes.States ι) = 0 := (inner_map_self_eq_zero _).mp z
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun u => ?_)
  exact congrArg (fun L : Modes.States ι →ₗ[ℂ] Modes.States ι => L u) this

/-- **One clock for every solution.** Take any solution. The mean share of each
    pair j, taken over all amplitudes of the waves, swings for ever with the one
    time log s / (2k), up to an error of at most K s^(-1/3). The numbers x and y
    depend on the solution and on the pair. The time does not. -/
theorem every_pair (m0 : 0 < m) (hG : Gentle G g (2 / 3)) {C L : ℝ} (T : Tame (Ours.ours (ι := ι) M m k0 low0 hU above) C L) (a : Solves (Ours.ours (ι := ι) M m k0 low0 hU above) (Ours.other m κ R G) Ψ Ψ') (hΨ : Sm Ψ) :
    let w := Ours.ours (ι := ι) M m k0 low0 hU above
    ∃ S K : ℝ, 1 ≤ S ∧ 0 ≤ K ∧ ∃ x y : ι → ℝ, ∀ s, S ≤ s → ∀ j,
      |(Clocked.matter (pack (grow 1 (amp w Ψ) (mom w Ψ Ψ') s)) (Modes.share j)).re - (x j * Real.cos (2 * m * (Real.log s / (2 * k))) + y j * Real.sin (2 * m * (Real.log s / (2 * k))))| ≤ K * s ^ (-(1 / 3) : ℝ) := by
  intro w
  obtain ⟨S, K, S1, K0, θ, h, -, -⟩ := one_time (m := 5 / 3) (ε := 1) T (other_gentle m0 hG) a hΨ (by norm_num) (by simp only [Ours.ours]; norm_num) (by simp only [Ours.ours]; norm_num) (by simp only [Ours.ours]; norm_num) (by norm_num)
  refine ⟨S, K, S1, K0, fun j => (θ (Modes.share j)).re, fun j => (θ (Modes.flow j)).re, fun s hs j => ?_⟩
  have b := h s hs (Modes.share j)
  have t : Clock.time (Ours.ours (n := n) (ι := ι) M m k0 low0 hU above).k (Ours.ours (n := n) (ι := ι) M m k0 low0 hU above).q s = Real.log s / (2 * k) := if_pos rfl
  rw [t, one_mul, show (Ours.ours (n := n) (ι := ι) M m k0 low0 hU above).H = Modes.calm m + ((M : ℝ) : ℂ) • 1 from rfl, later_shift, share_later, map_add, map_smul, map_smul] at b
  have r := (abs_re_le_norm _).trans b
  have P := Real.rpow_nonneg (by linarith : 0 ≤ s) (-(1 / 3))
  rw [show -((5 / 3 - 1) / 2 : ℝ) = -(1 / 3) by norm_num] at r
  have q := r.trans (mul_le_of_le_one_right (mul_nonneg K0 P) (Modes.share_le j))
  rw [sub_re, add_re, smul_eq_mul, smul_eq_mul, re_ofReal_mul, re_ofReal_mul] at q
  rwa [mul_comm (θ (Modes.share j)).re, mul_comm (θ (Modes.flow j)).re]

#print axioms whole
#print axioms one_time
#print axioms conserved
#print axioms gentle_add
#print axioms other_gentle
#print axioms ours_whole
#print axioms later_shift
#print axioms share_later
#print axioms every_pair
end Universe
