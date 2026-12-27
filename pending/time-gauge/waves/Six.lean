import Outcome
import Fairly

/- **One exact time for every solution of all six kinds**, among them the closed
   universe. -/
namespace Six
open Filter Topology Complex Packet Paths Exact Runs Shared Fixed Trial Equation Smooth Level Stands Undress Actual Weigh Spread Second Shapes Kinds Fairly
open scoped ContDiff

section general
variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n}
  {D : ℝ → Shape n → V →L[ℂ] V} {Ψ Ψ' Φ Φ' : ℝ → Shape n → V} {d p m : ℝ}

/-- **No solution of the constraint dies out**, for any smooth energy of the
    shape, if the constraint has the solution Φ that is needed for the
    comparison. -/
theorem lives (hU : ContDiff ℝ ∞ w.U) (hD : Gentle D d p) (sD : ∀ s x, (D s x : V →ₗ[ℂ] V).IsSymmetric) (r : Solves w D Ψ Ψ') (r' : Solves w D Φ Φ') (hΦ : Sm Φ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2)
    {s : ℝ} (s0 : 0 < s) (start : pack (amp w Φ s) = pack (mom w Ψ Ψ' s) ∧ pack (mom w Φ Φ' s) = -pack (amp w Ψ s))
    (z1 : Tendsto (fun s => ‖pack (amp w Ψ s)‖) atTop (𝓝 0)) (z2 : Tendsto (fun s => ‖pack (mom w Ψ Ψ' s)‖) atTop (𝓝 0)) : pack (amp w Ψ s) = 0 ∧ pack (mom w Ψ Ψ' s) = 0 :=
  Outcome.lives hU (Equation.runs hD.smooth.cont r) (Equation.runs hD.smooth.cont r') (amp_smooth hΦ) (mild hD r' hΦ m0 m1 m2) (fun _ h => Universe.rest_sym hD.smooth.cont sD r r' h) s0 start z1 z2

variable [CompleteSpace V]

/-- **Every solution of the constraint, as a whole**, comes as close as one likes
    to waves with fixed amplitudes and matter that turns with one time. -/
theorem whole (F : Fair w C a b e) (hD : Gentle D d p) (r : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∃ φ ψ : Shape n → V, Ok φ ∧ Ok ψ ∧ ∀ t, S ≤ t →
      ‖pack (amp w Ψ t) - (pack (wave w 1 φ t) + pack (wave w (-1) ψ t))‖ ≤ δ ∧
      ‖pack (mom w Ψ Ψ' t) - (-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t))‖ ≤ δ :=
  Outcome.whole F (Equation.runs hD.smooth.cont r) (amp_smooth hΨ) (mild hD r hΨ m0 m1 m2) δ0

/-- **The matter of every solution of the constraint follows one exact time.** -/
theorem one_time (F : Fair w C a b e) (hD : Gentle D d p) (r : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ θ : (V →L[ℂ] V) →L[ℂ] ℂ,
      (∀ δ : ℝ, 0 < δ → ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s → ∀ M, ‖Clocked.matter (pack (grow ε (amp w Ψ) (mom w Ψ Ψ') s)) M - θ (Clocked.later w.H (ε * Clock.time w.k w.q s) M)‖ ≤ δ * ‖M‖) ∧
      (∀ M, (∀ x, 0 ≤ (inner ℂ x (M x)).re) → 0 ≤ (θ M).re) ∧
      Tendsto (fun s => ‖pack (grow ε (amp w Ψ) (mom w Ψ Ψ') s)‖ ^ 2) atTop (𝓝 (θ 1).re) :=
  Outcome.one_time F (Equation.runs hD.smooth.cont r) (amp_smooth hΨ) (mild hD r hΨ m0 m1 m2) hε

/-- **The state that turns is not empty.** If the growing part outweighs the
    shrinking part at one size, then the final state θ of the matter has at least
    the difference as its weight. -/
theorem full (F : Fair w C a b e) (hD : Gentle D d p) (sD : ∀ s x, (D s x : V →ₗ[ℂ] V).IsSymmetric) (r : Solves w D Ψ Ψ') (hΨ : Sm Ψ) (m0 : 1 < m) (m1 : m ≤ w.q + p) (m2 : m ≤ w.q + 2) :
    ∃ θ : (V →L[ℂ] V) →L[ℂ] ℂ,
      (∀ δ : ℝ, 0 < δ → ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s → ∀ M, ‖Clocked.matter (pack (grow 1 (amp w Ψ) (mom w Ψ Ψ') s)) M - θ (Clocked.later w.H (Clock.time w.k w.q s) M)‖ ≤ δ * ‖M‖) ∧
      ∀ s, 0 < s → ‖pack (grow 1 (amp w Ψ) (mom w Ψ Ψ') s)‖ ^ 2 - ‖pack (grow (-1) (amp w Ψ) (mom w Ψ Ψ') s)‖ ^ 2 ≤ (θ 1).re := by
  obtain ⟨θ, h1, -, h3⟩ := one_time F hD r hΨ m0 m1 m2 (ε := 1) (by norm_num)
  refine ⟨θ, by simpa only [one_mul] using h1, fun s s0 => ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun t t0 => ?_)⟩
  rw [Outcome.weight F.smooth (Equation.runs hD.smooth.cont r) (amp_smooth hΨ) (fun _ h => Universe.rest_sym hD.smooth.cont sD r r h) s0 t0]
  linarith [sq_nonneg ‖pack (grow (-1) (amp w Ψ) (mom w Ψ Ψ') t)‖]

end general

/-! ## A universe like ours, with waves of any strength -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k low M m R g a b c l : ℝ} {k0 : 0 < k} {low0 : 0 ≤ low} {κ : ι → ℝ} {G : ℝ → Shape 2 → Modes.States ι →L[ℂ] Modes.States ι} {Ψ Ψ' : ℝ → Shape 2 → Modes.States ι}

/-- **The shape energy is fair for all numbers a, b, c.** The condition on the
    speed of light holds with nothing to spare. -/
theorem bent_fair (l0 : 0 ≤ l) {hU : ContDiff ℝ 2 fun x => l * bent a b c x} {above : ∀ x, -low ≤ l * bent a b c x} :
    Fair (Ours.ours (ι := ι) M m k0 low0 hU above) (low + 1) 64 (48 * (|a * b| + |b * c| + |c * a|) * l) way where
  smooth := contDiff_const.mul (bent_smooth a b c)
  one x := by
    have := above x
    show 1 ≤ l * bent a b c x + (low + 1); linarith
  a0 := by norm_num
  b0 := by positivity
  curve x := by
    have hb := bent_smooth a b c
    have e1 : ∀ j, tilt (fun x => l * bent a b c x) (axis j) = fun x => l * tilt (bent a b c) (axis j) x := fun j => funext fun x =>
      (along (real_one (contDiff_const.mul hb)) (axis j) x).unique ((along (real_one hb) (axis j) x).const_mul l)
    have e2 : ∀ j, tilt (tilt (fun x => l * bent a b c x) (axis j)) (axis j) x = l * tilt (tilt (bent a b c) (axis j)) (axis j) x := fun j => by
      rw [e1]
      exact (along (real_one (contDiff_const.mul (tilt_top hb _))) (axis j) x).unique ((along (real_one (tilt_top hb _)) (axis j) x).const_mul l)
    show ∑ j, tilt (tilt (fun x => l * bent a b c x) (axis j)) (axis j) x ≤ 64 * (l * bent a b c x + (low + 1)) + _
    rw [Finset.sum_congr rfl fun j _ => e2 j, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (bent_bends a b c x) l0
    linarith
  cone i := by
    have : Real.sqrt (4 / 9) = 2 / 3 := by rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    show 2 * (Real.sqrt (4 / 9) * ‖way i‖) ≤ 2 / 3 + 2
    rw [way_norm, this]; norm_num

/-- The energy of each of the six kinds has a lowest value. -/
theorem six_above (h : (a, b, c) ∈ kinds) (l0 : 0 ≤ l) (x : Shape 2) : -(5 / 2 * l) ≤ l * bent a b c x := by
  have := mul_le_mul_of_nonneg_left (above h x).1 l0
  linarith

/-- The universe with waves of one of the six kinds. -/
noncomputable def cosmos (M m : ℝ) (k0 : 0 < k) (l0 : 0 ≤ l) (h : (a, b, c) ∈ kinds) : World 2 (Modes.States ι) :=
  Ours.ours (ι := ι) M m k0 (by positivity : 0 ≤ 5 / 2 * l) (contDiff_const.mul (Shapes.smooth a b c)) (six_above h l0)

/-- **Every solution, as a whole, for all six kinds**: flat space, standing and
    running waves, open and closed space. -/
theorem six_whole (l0 : 0 ≤ l) (h : (a, b, c) ∈ kinds) (m0 : 0 < m) (hG : Gentle G g (2 / 3)) (r : Solves (cosmos (ι := ι) M m k0 l0 h) (Ours.other m κ R G) Ψ Ψ') (hΨ : Sm Ψ) {δ : ℝ} (δ0 : 0 < δ) :
    let w := cosmos (ι := ι) M m k0 l0 h
    ∃ S : ℝ, 1 ≤ S ∧ ∃ φ ψ : Shape 2 → Modes.States ι, Ok φ ∧ Ok ψ ∧ ∀ t, S ≤ t →
      ‖pack (amp w Ψ t) - (pack (wave w 1 φ t) + pack (wave w (-1) ψ t))‖ ≤ δ ∧
      ‖pack (mom w Ψ Ψ' t) - (-I) • (pack (wave w 1 φ t) - pack (wave w (-1) ψ t))‖ ≤ δ :=
  whole (m := 5 / 3) (bent_fair l0) (Universe.other_gentle m0 hG) r hΨ (by norm_num) (by simp only [Ours.ours]; norm_num) (by simp only [Ours.ours]; norm_num) δ0

/-- **One clock for every solution, for all six kinds.** Take any solution. The
    mean share of each pair j, taken over all amplitudes of the waves, swings for
    ever with the one time log s / (2k), up to an error that goes to zero. The
    numbers x and y depend on the solution and on the pair. The time does not. -/
theorem six_pairs (l0 : 0 ≤ l) (h : (a, b, c) ∈ kinds) (m0 : 0 < m) (hG : Gentle G g (2 / 3)) (r : Solves (cosmos (ι := ι) M m k0 l0 h) (Ours.other m κ R G) Ψ Ψ') (hΨ : Sm Ψ) :
    let w := cosmos (ι := ι) M m k0 l0 h
    ∃ x y : ι → ℝ, ∀ δ : ℝ, 0 < δ → ∃ S : ℝ, 1 ≤ S ∧ ∀ s, S ≤ s → ∀ j,
      |(Clocked.matter (pack (grow 1 (amp w Ψ) (mom w Ψ Ψ') s)) (Modes.share j)).re - (x j * Real.cos (2 * m * (Real.log s / (2 * k))) + y j * Real.sin (2 * m * (Real.log s / (2 * k))))| ≤ δ := by
  intro w
  obtain ⟨θ, H, -, -⟩ := one_time (w := w) (m := 5 / 3) (ε := 1) (bent_fair l0) (Universe.other_gentle m0 hG) r hΨ (by norm_num) (by simp only [w, cosmos, Ours.ours]; norm_num) (by simp only [w, cosmos, Ours.ours]; norm_num) (by norm_num)
  refine ⟨fun j => (θ (Modes.share j)).re, fun j => (θ (Modes.flow j)).re, fun δ δ0 => ?_⟩
  obtain ⟨S, S1, hS⟩ := H δ δ0
  refine ⟨S, S1, fun s hs j => ?_⟩
  have b := hS s hs (Modes.share j)
  have t : Clock.time w.k w.q s = Real.log s / (2 * k) := if_pos rfl
  rw [t, one_mul, show w.H = Modes.calm m + ((M : ℝ) : ℂ) • 1 from rfl, Universe.later_shift, Universe.share_later, map_add, map_smul, map_smul] at b
  have q := ((abs_re_le_norm _).trans b).trans (mul_le_of_le_one_right δ0.le (Modes.share_le j))
  rw [sub_re, add_re, smul_eq_mul, smul_eq_mul, re_ofReal_mul, re_ofReal_mul] at q
  rwa [mul_comm (θ (Modes.share j)).re, mul_comm (θ (Modes.flow j)).re]

/-- What thins out is symmetric. -/
theorem other_sym (sG : ∀ s x, (G s x : Modes.States ι →ₗ[ℂ] Modes.States ι).IsSymmetric) (s : ℝ) (x : Shape 2) : (Ours.other m κ R G s x : Modes.States ι →ₗ[ℂ] Modes.States ι).IsSymmetric :=
  Modes.add_sym (Modes.add_sym ((Modes.energy_sym m κ s).sub (Modes.calm_sym m)) (Modes.smul_sym Modes.one_sym _)) (sG s x)

/-- **No solution dies out, for all six kinds**, if the constraint has the
    solution Φ that is needed for the comparison. -/
theorem six_lives (l0 : 0 ≤ l) (h : (a, b, c) ∈ kinds) (m0 : 0 < m) (hG : Gentle G g (2 / 3)) (sG : ∀ s x, (G s x : Modes.States ι →ₗ[ℂ] Modes.States ι).IsSymmetric) {Φ Φ' : ℝ → Shape 2 → Modes.States ι}
    (r : Solves (cosmos (ι := ι) M m k0 l0 h) (Ours.other m κ R G) Ψ Ψ') (r' : Solves (cosmos (ι := ι) M m k0 l0 h) (Ours.other m κ R G) Φ Φ') (hΦ : Sm Φ) {s : ℝ} (s0 : 0 < s) :
    let w := cosmos (ι := ι) M m k0 l0 h
    pack (amp w Φ s) = pack (mom w Ψ Ψ' s) ∧ pack (mom w Φ Φ' s) = -pack (amp w Ψ s) →
    Tendsto (fun s => ‖pack (amp w Ψ s)‖) atTop (𝓝 0) → Tendsto (fun s => ‖pack (mom w Ψ Ψ' s)‖) atTop (𝓝 0) → pack (amp w Ψ s) = 0 ∧ pack (mom w Ψ Ψ' s) = 0 := fun start z1 z2 =>
  lives (m := 5 / 3) (contDiff_const.mul (bent_smooth a b c)) (Universe.other_gentle m0 hG) (fun s x => other_sym sG s x) r r' hΦ (by norm_num) (by simp only [cosmos, Ours.ours]; norm_num) (by simp only [cosmos, Ours.ours]; norm_num) s0 start z1 z2

#print axioms lives
#print axioms whole
#print axioms one_time
#print axioms full
#print axioms bent_fair
#print axioms six_whole
#print axioms six_lives
#print axioms six_pairs
end Six
