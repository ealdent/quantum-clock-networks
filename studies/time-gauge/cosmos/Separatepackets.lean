import Wholeweight
import Strongweak

/- **Two packets with different starts have little in common.**

A packet at the start `z`, a place and a momentum of the heavy variables, is a wave with the phase `K`, a width `M` and a cut at the distance `R`. `look` is its conjugate. `mass` is the sum of its square, which does not depend on the start (`look_mass`). `common` is what two packets have in common, and `apart` is the squared distance of two starts, with places and momenta added.

**What is proved.**
1. `spread`: the square of the distance from the middle, averaged over a packet, is at most a number divided by `K`. The proof adds up the slope of `x` times a power of the cut times the square of the packet, which gives zero. It needs no value and no lower bound of a Gaussian integral.
2. `places` and `momenta`: one component of the distance of two starts times what the packets have in common is at most a number divided by `√K`, times the roots of the two masses. For places the distance is split into the distances from the two middles. For momenta one adds up by parts once: the phase gives the factor `K` times the difference of the momenta, and everything else costs at most `√K`.
3. `little`: so `apart z z' * ‖common‖² ≤ C / K * mass * mass'`, for every `K ≥ 1` and all starts, with widths that may be different. `C` depends only on the number of variables, on `R` and on the bounds for the widths.

No bound for the momenta is needed, and the case of near places needs no separate proof.

**What this does not show.** For packets with a fixed distance the true value is much smaller than `1 / √K`. This is not proved, because `1 / √K` is enough. The bound says nothing if the distance of the starts is of the order `1 / √K` or less. -/
namespace Separatepackets
open MeasureTheory Set Topology Function Movingwave Goodwave Historywave Manytones Manyheavy Anyevolution

variable {ι : Type*} [Fintype ι]

/-! ### How far a packet reaches -/

/-- The third root of the cut. -/
noncomputable def stay (R r : ℝ) : ℝ := max (1 - rim R r ^ 3) 0

theorem stay_nonneg (R r : ℝ) : 0 ≤ stay R r := le_max_right _ _
theorem rim_nonneg (R r : ℝ) : 0 ≤ rim R r := le_max_right _ _
theorem rim_cont (R : ℝ) : Continuous (rim R) := by unfold rim; fun_prop
theorem stay_cont (R : ℝ) : Continuous (stay R) := by unfold stay rim; fun_prop
theorem cut_stay (R r : ℝ) : cut R r = stay R r ^ 3 := rfl

theorem stay_out {R r : ℝ} (R0 : 0 < R) (h : R ^ 2 ≤ r) : stay R r = 0 := by
  have := (cut_far R0 h).1
  rw [cut_stay] at this
  exact pow_eq_zero_iff (by norm_num) |>.mp this

/-- The slope of the fifth power. -/
theorem stay_moves (R r : ℝ) : HasDerivAt (fun r => stay R r ^ 5) (-(30 / R ^ 2 * (stay R r ^ 4 * rim R r ^ 2))) r := by
  have a := HasDerivAt.comp r (h₂ := fun u : ℝ => max u 0 ^ 5) (Strongweak.power_slope 3 (1 - rim R r ^ 3)) (rim_cube R r)
  refine a.congr_deriv ?_
  rw [stay]
  push_cast
  ring

/-- The size of a packet squared, without the cut. -/
noncomputable def bell (K : ℝ) (M : ι → ι → ℂ) (x : ι → ℝ) : ℝ := Real.exp (-(K * hold M x))

theorem bell_pos (K : ℝ) (M : ι → ι → ℂ) (x : ι → ℝ) : 0 < bell K M x := Real.exp_pos _
theorem bell_cont (K : ℝ) (M : ι → ι → ℂ) : Continuous (bell K M) := by
  have := hold_cont M
  unfold bell; fun_prop

theorem hold_phase (M : ι → ι → ℂ) (x : ι → ℝ) : hold M x = 2 * (phase 0 0 M x).im := by
  have h : (∑ i, (x i : ℂ) * bend M x i).im = hold M x := by
    rw [hold, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_ofReal_mul, bend, Complex.im_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.im_mul_ofReal]; ring
  have e : phase 0 0 M x = ((1 / 2 : ℝ) : ℂ) * ∑ i, (x i : ℂ) * bend M x i := by simp [phase]
  rw [e, Complex.im_ofReal_mul, h]
  ring

theorem hold_bend (M : ι → ι → ℂ) (x : ι → ℝ) : ∑ i, x i * (bend M x i).im = hold M x := by
  rw [hold]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bend, Complex.im_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Complex.im_mul_ofReal]; ring

theorem bend_cont (M : ι → ι → ℂ) (i : ι) : Continuous fun x : ι → ℝ => bend M x i := by unfold bend; fun_prop

theorem outside {R : ℝ} {x : ι → ℝ} (h : x ∉ {q : ι → ℝ | far (q - 0) ≤ R ^ 2}) : R ^ 2 ≤ far x := by
  have := (not_le.mp (show ¬far (x - 0) ≤ R ^ 2 from h)).le
  rwa [sub_zero] at this

/-- What is zero outside a ball can be added up. -/
theorem fits {E : Type*} [NormedAddCommGroup E] {R : ℝ} (a : ι → ℝ) {f : (ι → ℝ) → E} (c : Continuous f) (z : ∀ q, R ^ 2 < far (q - a) → f q = 0) : Integrable f :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.intro (Wholeweight.ball_compact R a) fun q hq => z q (not_le.mp hq))

section
variable [DecidableEq ι]

theorem hold_side {M : ι → ι → ℂ} (even : ∀ i j, M i j = M j i) (x : ι → ℝ) (i : ι) : HasDerivAt (fun t : ℝ => hold M (x + t • along i)) (2 * (bend M x i).im) 0 := by
  have a := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (phase_side (A := 0) (p := 0) even x 0 i)).const_mul 2
  simp only [sub_zero] at a
  simp only [hold_phase]
  refine a.congr_deriv ?_
  simp

/-- The function whose slopes are added up in `spread`, and its slope. -/
noncomputable def flow (K R : ℝ) (M : ι → ι → ℂ) (i : ι) (x : ι → ℝ) : ℝ := x i * stay R (far x) ^ 5 * bell K M x
noncomputable def flow₁ (K R : ℝ) (M : ι → ι → ℂ) (i : ι) (x : ι → ℝ) : ℝ :=
  (stay R (far x) ^ 5 - 60 / R ^ 2 * (x i ^ 2 * (stay R (far x) ^ 4 * rim R (far x) ^ 2)) - 2 * K * (x i * (bend M x i).im * stay R (far x) ^ 5)) * bell K M x

theorem flow_slope (K R : ℝ) {M : ι → ι → ℂ} (even : ∀ i j, M i j = M j i) (i : ι) : Slope (along i) (flow K R M i) (flow₁ K R M i) := fun x => by
  have a : HasDerivAt (fun t : ℝ => (x + t • along i) i) 1 0 := by simpa [along_self] using step x 0 i i
  have b := (stay_moves R (far (x + (0 : ℝ) • along i - 0))).comp (0 : ℝ) (far_side x 0 i)
  have c := ((hold_side even x i).const_mul K).neg.exp
  simp only [sub_zero] at b
  refine ((a.mul b).mul c).congr_deriv ?_
  simp only [zero_smul, add_zero, comp_apply, Pi.mul_apply, Pi.neg_apply, flow₁, bell]
  ring

omit [DecidableEq ι] in
theorem flow₁_cont (K R : ℝ) (M : ι → ι → ℂ) (i : ι) : Continuous (flow₁ K R M i) := by
  have := bell_cont K M
  have := (stay_cont R).comp (far_cont (ι := ι))
  have := (rim_cont R).comp (far_cont (ι := ι))
  have := Complex.continuous_im.comp (bend_cont M i)
  simp only [comp_def] at *
  unfold flow₁
  fun_prop

omit [DecidableEq ι] in
theorem flow_cont (K R : ℝ) (M : ι → ι → ℂ) (i : ι) : Continuous (flow K R M i) := by
  have := bell_cont K M
  have := (stay_cont R).comp (far_cont (ι := ι))
  simp only [comp_def] at *
  unfold flow
  fun_prop

omit [DecidableEq ι] in
theorem flow_sum (K R : ℝ) (M : ι → ι → ℂ) (x : ι → ℝ) : ∑ i, flow₁ K R M i x =
    (Fintype.card ι * stay R (far x) ^ 5 - 60 / R ^ 2 * (far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2)) - 2 * K * (hold M x * stay R (far x) ^ 5)) * bell K M x := by
  simp only [flow₁]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hold_bend]
  simp [far]

/-- The slopes add up to nothing. -/
theorem flow_zero (K : ℝ) {R : ℝ} (R0 : 0 < R) {M : ι → ι → ℂ} (even : ∀ i j, M i j = M j i) : ∫ x, ∑ i, flow₁ K R M i x = 0 := by
  have out : ∀ x ∉ {q : ι → ℝ | far (q - 0) ≤ R ^ 2}, stay R (far x) = 0 := fun x hx => stay_out R0 (outside hx)
  have z : ∀ i, ∀ x ∉ {q : ι → ℝ | far (q - 0) ≤ R ^ 2}, flow₁ K R M i x = 0 := fun i x hx => by simp [flow₁, out x hx]
  rw [integral_finset_sum _ fun i _ => fits 0 (flow₁_cont K R M i) fun q hq => z i q (not_le.mpr hq)]
  exact Finset.sum_eq_zero fun i _ => no_slope (Wholeweight.ball_compact R 0) (flow_cont K R M i) (flow₁_cont K R M i) (fun x hx => by simp [flow, out x hx]) (z i) (flow_slope K R even i)
end

/-- The mass of a packet: its square, added up. -/
noncomputable def mass (K R : ℝ) (M : ι → ι → ℂ) : ℝ := ∫ x, cut R (far x) ^ 2 * bell K M x
/-- The square of the distance, added up with the square of the packet. -/
noncomputable def reach (K R : ℝ) (M : ι → ι → ℂ) : ℝ := ∫ x, far x * cut R (far x) ^ 2 * bell K M x
/-- What the slope of the cut gives. -/
noncomputable def edge (K R : ℝ) (M : ι → ι → ℂ) : ℝ := ∫ x, far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2) * bell K M x

/-- The inequality between the powers at each point. -/
theorem powers {R : ℝ} (R0 : 0 < R) {n : ℝ} (n0 : 0 ≤ n) {r : ℝ} (r0 : 0 ≤ r) :
    n * stay R r ^ 5 ≤ (2 * n + n ^ 2) * stay R r ^ 6 + 30 / R ^ 2 * (r * (stay R r ^ 4 * rim R r ^ 2)) := by
  have v0 := rim_nonneg R r
  have s0 := stay_nonneg R r
  have sv : 1 - rim R r ^ 3 ≤ stay R r := le_max_left _ _
  obtain ⟨v, hv⟩ : ∃ v, v = rim R r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = stay R r := ⟨_, rfl⟩
  rw [← hv] at v0 sv ⊢
  rw [← hs] at s0 sv ⊢
  rcases le_or_gt v (1 / 2) with h | h
  · have : v ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
    have hs2 : 1 ≤ 2 * s := by linarith
    have a : n * s ^ 5 * 1 ≤ n * s ^ 5 * (2 * s) := mul_le_mul_of_nonneg_left hs2 (by positivity)
    have b : 0 ≤ n ^ 2 * s ^ 6 + 30 / R ^ 2 * (r * (s ^ 4 * v ^ 2)) := by positivity
    nlinarith
  · have hr : v = 2 * r / R ^ 2 - 1 := by
      rw [hv, rim]; refine max_eq_left ?_
      by_contra c
      rw [hv, rim, max_eq_right (not_le.mp c).le] at h
      linarith
    have q : 3 / 4 ≤ r / R ^ 2 := by
      have : 2 * r / R ^ 2 = 2 * (r / R ^ 2) := by ring
      linarith
    have w : 5 ≤ 30 * (r / R ^ 2) * v ^ 2 := by
      have v2 : (1 / 2 : ℝ) ^ 2 ≤ v ^ 2 := by gcongr
      nlinarith
    have e : 30 / R ^ 2 * (r * (s ^ 4 * v ^ 2)) = 30 * (r / R ^ 2) * v ^ 2 * s ^ 4 := by ring
    have w' : 5 * s ^ 4 ≤ 30 * (r / R ^ 2) * v ^ 2 * s ^ 4 := mul_le_mul_of_nonneg_right w (by positivity)
    have t : 0 ≤ s ^ 4 * ((n * s - 1) ^ 2) := by positivity
    have u : 0 ≤ n * s ^ 6 := by positivity
    have t' : 0 ≤ n * s ^ 5 := by positivity
    rw [e]
    nlinarith

section
variable {K R μ : ℝ} {M : ι → ι → ℂ}

theorem mass_cont (K R : ℝ) (M : ι → ι → ℂ) : Continuous fun x : ι → ℝ => cut R (far x) ^ 2 * bell K M x := by
  have := bell_cont K M
  have := (cut_cont R).comp (far_cont (ι := ι))
  simp only [comp_def] at *
  fun_prop
theorem reach_cont (K R : ℝ) (M : ι → ι → ℂ) : Continuous fun x : ι → ℝ => far x * cut R (far x) ^ 2 * bell K M x := by
  have := mass_cont K R M
  have := far_cont (ι := ι)
  simp only [mul_assoc]
  fun_prop
theorem edge_cont (K R : ℝ) (M : ι → ι → ℂ) : Continuous fun x : ι → ℝ => far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2) * bell K M x := by
  have := bell_cont K M
  have := (stay_cont R).comp (far_cont (ι := ι))
  have := (rim_cont R).comp (far_cont (ι := ι))
  have := far_cont (ι := ι)
  simp only [comp_def] at *
  fun_prop

theorem mass_fits (K : ℝ) (R0 : 0 < R) (M : ι → ι → ℂ) : Integrable fun x : ι → ℝ => cut R (far x) ^ 2 * bell K M x :=
  fits 0 (mass_cont K R M) fun x hx => by rw [(cut_far R0 (by simpa using hx.le)).1]; simp
theorem reach_fits (K : ℝ) (R0 : 0 < R) (M : ι → ι → ℂ) : Integrable fun x : ι → ℝ => far x * cut R (far x) ^ 2 * bell K M x :=
  fits 0 (reach_cont K R M) fun x hx => by rw [(cut_far R0 (by simpa using hx.le)).1]; simp
theorem edge_fits (K : ℝ) (R0 : 0 < R) (M : ι → ι → ℂ) : Integrable fun x : ι → ℝ => far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2) * bell K M x :=
  fits 0 (edge_cont K R M) fun x hx => by rw [stay_out R0 (by simpa using hx.le)]; simp

theorem mass_pos (K : ℝ) (R0 : 0 < R) (M : ι → ι → ℂ) : 0 < mass K R M := by
  refine (mass_cont K R M).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ (fun x => mul_nonneg (sq_nonneg _) (bell_pos _ _ _).le) ?_
  · exact HasCompactSupport.intro (Wholeweight.ball_compact R 0) fun x hx => by rw [(cut_far R0 (outside hx)).1]; simp
  · have : far (0 : ι → ℝ) = 0 := by simp [far]
    rw [this, (cut_near R0 (by positivity)).1]
    exact (mul_pos (by norm_num) (bell_pos _ _ _)).ne'
theorem reach_nonneg (K R : ℝ) (M : ι → ι → ℂ) : 0 ≤ reach K R M := integral_nonneg fun x => mul_nonneg (mul_nonneg (far_nonneg x) (sq_nonneg _)) (bell_pos _ _ _).le
theorem edge_nonneg (K R : ℝ) (M : ι → ι → ℂ) : 0 ≤ edge K R M := integral_nonneg fun x => mul_nonneg (mul_nonneg (far_nonneg x) (by positivity)) (bell_pos _ _ _).le

/-- **A packet is narrow.** The square of the distance from its middle, averaged over the packet, is at most a number divided by `K`. What the slope of the cut gives is bounded in the same way. No lower bound for the mass is needed. -/
theorem spread [DecidableEq ι] (K0 : 0 ≤ K) (R0 : 0 < R) (even : ∀ i j, M i j = M j i) (low : ∀ x, μ * far x ≤ hold M x) (μ0 : 0 ≤ μ) :
    30 / R ^ 2 * edge K R M + 2 * K * μ * reach K R M ≤ (2 * Fintype.card ι + (Fintype.card ι : ℝ) ^ 2) * mass K R M := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * Fintype.card ι + (Fintype.card ι : ℝ) ^ 2 := ⟨_, rfl⟩
  have point : ∀ x : ι → ℝ, ∑ i, flow₁ K R M i x ≤ N * (cut R (far x) ^ 2 * bell K M x) - 30 / R ^ 2 * (far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2) * bell K M x) - 2 * K * μ * (far x * cut R (far x) ^ 2 * bell K M x) := fun x => by
    have p := powers R0 (n := Fintype.card ι) (Nat.cast_nonneg _) (far_nonneg x)
    have s0 := stay_nonneg R (far x)
    have s1 : stay R (far x) ≤ 1 := max_le (by linarith [pow_nonneg (rim_nonneg R (far x)) 3]) zero_le_one
    have h0 : 0 ≤ μ * far x := mul_nonneg μ0 (far_nonneg x)
    have b : μ * far x * stay R (far x) ^ 6 ≤ hold M x * stay R (far x) ^ 5 := by
      rw [pow_succ _ 5]
      have : stay R (far x) ^ 5 * stay R (far x) ≤ stay R (far x) ^ 5 := mul_le_of_le_one_right (by positivity) s1
      exact mul_le_mul (low x) this (by positivity) (h0.trans (low x))
    have b' := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * K)
    rw [flow_sum, cut_stay, hN]
    calc _ ≤ ((2 * Fintype.card ι + (Fintype.card ι : ℝ) ^ 2) * stay R (far x) ^ 6 - 30 / R ^ 2 * (far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2)) - 2 * K * μ * (far x * stay R (far x) ^ 6)) * bell K M x := by
          refine mul_le_mul_of_nonneg_right ?_ (bell_pos _ _ _).le
          have e : 60 / R ^ 2 * (far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2)) = 30 / R ^ 2 * (far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2)) + 30 / R ^ 2 * (far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2)) := by ring
          linarith
      _ = _ := by ring
  have i₁ := (mass_fits K R0 M).const_mul N
  have i₂ := (edge_fits K R0 M).const_mul (30 / R ^ 2)
  have i₃ := (reach_fits K R0 M).const_mul (2 * K * μ)
  have out : ∀ x : ι → ℝ, R ^ 2 < far (x - 0) → ∑ i, flow₁ K R M i x = 0 := fun x hx => by
    rw [flow_sum, stay_out R0 (by simpa using hx.le)]; simp
  have h := integral_mono (fits 0 (continuous_finset_sum _ fun i _ => flow₁_cont K R M i) out) ((i₁.sub i₂).sub i₃) point
  have e₁ := integral_sub (i₁.sub i₂) i₃
  have e₂ := integral_sub i₁ i₂
  rw [flow_zero K R0 even] at h
  simp only [Pi.sub_apply, integral_const_mul] at e₁ e₂ h
  rw [← hN]
  simp only [mass, edge, reach]
  linarith
end

/-! ### Two packets -/

/-- **The widths that are allowed**: symmetric, with an imaginary part of at least `μ`, and with entries of at most `b`. -/
structure Width (μ b : ℝ) (M : ι → ι → ℂ) : Prop where
  even : ∀ i j, M i j = M j i
  low : ∀ x, μ * far x ≤ hold M x
  size : ∀ i j, ‖M i j‖ ≤ b

/-- The conjugate of the packet at the start `z`, a place and a momentum. -/
noncomputable def look (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (q : ι → ℝ) : ℂ := wave K R 1 0 z.2 (bar M) (q - z.1)
/-- What is left of its slope without the term with the momentum. -/
noncomputable def rest (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) (q : ι → ℝ) : ℂ :=
  Wholeweight.glow K M z.2 (q - z.1) * (-(Complex.I * K * bend (bar M) (q - z.1) i) * (cut R (far (q - z.1)) : ℂ) + (cut₁ R (far (q - z.1)) * (2 * (q - z.1) i) : ℝ))

theorem look_glow (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (q : ι → ℝ) : look K R M z q = Wholeweight.glow K M z.2 (q - z.1) * (cut R (far (q - z.1)) : ℂ) := by
  rw [look, wave, one_mul, Wholeweight.glow]

theorem look_cont (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) : Continuous (look K R M z) := by
  have a := (Wholeweight.glow_cont K M z.2).comp (continuous_id.sub (continuous_const (y := z.1)))
  exact (a.mul (Wholeweight.cut_back R z.1)).congr fun q => (look_glow K R M z q).symm

theorem rest_cont (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) : Continuous (rest K R M z i) := by
  have a := (Wholeweight.glow_cont K M z.2).comp (continuous_id.sub (continuous_const (y := z.1)))
  have b := (bend_cont (bar M) i).comp (continuous_id.sub (continuous_const (y := z.1)))
  have c := Wholeweight.cut_back R z.1
  have d := (cut₁_cont R).comp (far_cont.comp (continuous_id.sub (continuous_const (y := z.1))))
  simp only [comp_def, id] at a b d
  unfold rest
  fun_prop

theorem look_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) {q : ι → ℝ} (h : R ^ 2 ≤ far (q - z.1)) : look K R M z q = 0 := by
  rw [look_glow, (cut_far R0 h).1]; simp
theorem rest_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) {q : ι → ℝ} (h : R ^ 2 ≤ far (q - z.1)) : rest K R M z i q = 0 := by
  rw [rest, (cut_far R0 h).1, (cut_far R0 h).2.1]; simp

theorem look_sq (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) (q : ι → ℝ) : ‖look K R M z q‖ ^ 2 = cut R (far (q - z.1)) ^ 2 * bell K M (q - z.1) := by
  rw [look_glow, norm_mul, mul_pow, Wholeweight.glow_size, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm, bell]

/-- The slope of the packet: a large number times the packet, and the rest. -/
theorem look_slope [DecidableEq ι] (K R : ℝ) {M : ι → ι → ℂ} (even : ∀ i j, M i j = M j i) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    Slope (along i) (look K R M z) fun q => -(Complex.I * K * z.2 i) * look K R M z q + rest K R M z i q := fun q => by
  refine (wave_side K R 1 (A := 0) (p := z.2) (N := bar M) (fun i j => by rw [bar, bar, even]) z.1 i q).congr_deriv ?_
  beta_reduce
  rw [look_glow, rest, wave₁, side, Wholeweight.glow]
  ring

/-- The square of a packet, added up, does not depend on the start. -/
theorem look_mass (K R : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) : ∫ q, ‖look K R M z q‖ ^ 2 = mass K R M := by
  simp only [look_sq]
  exact integral_sub_right_eq_self (fun x => cut R (far x) ^ 2 * bell K M x) z.1

theorem look_fits {R : ℝ} (R0 : 0 < R) (K : ℝ) (M : ι → ι → ℂ) (z : (ι → ℝ) × (ι → ℝ)) : Integrable fun q => ‖look K R M z q‖ ^ 2 :=
  fits z.1 ((look_cont K R M z).norm.pow 2) fun q hq => by rw [look_out R0 K M z hq.le]; simp

/-- The rest at each point. -/
theorem rest_le {K R μ b : ℝ} {M : ι → ι → ℂ} (w : Width μ b M) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) (q : ι → ℝ) :
    ‖rest K R M z i q‖ ^ 2 ≤ 2 * K ^ 2 * (Fintype.card ι * b) ^ 2 * (far (q - z.1) * cut R (far (q - z.1)) ^ 2 * bell K M (q - z.1)) + 2592 / R ^ 4 * (far (q - z.1) * (stay R (far (q - z.1)) ^ 4 * rim R (far (q - z.1)) ^ 2) * bell K M (q - z.1)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = q - z.1 := ⟨_, rfl⟩
  have f0 := far_nonneg x
  have B : ‖bend (bar M) x i‖ ^ 2 ≤ (Fintype.card ι * b) ^ 2 * far x := by
    have := pow_le_pow_left₀ (norm_nonneg _) (bend_le (N := bar M) (b := b) (fun i j => by rw [bar, RCLike.norm_conj]; exact w.size i j) x i) 2
    rwa [mul_pow, Real.sq_sqrt f0] at this
  have X : x i ^ 2 ≤ far x := Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have v0 := rim_nonneg R (far x)
  have s0 := stay_nonneg R (far x)
  have sv : stay R (far x) ^ 4 * rim R (far x) ^ 4 ≤ stay R (far x) ^ 4 * rim R (far x) ^ 2 := by
    rcases le_total (rim R (far x)) 1 with h | h
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one v0 h (by norm_num)) (by positivity)
    · have : stay R (far x) = 0 := max_eq_right (by linarith [one_le_pow₀ h (n := 3)])
      rw [this]; simp
  have C : cut₁ R (far x) ^ 2 ≤ 324 / R ^ 4 * (stay R (far x) ^ 4 * rim R (far x) ^ 2) := by
    have : cut₁ R (far x) ^ 2 = 324 / R ^ 4 * (stay R (far x) ^ 4 * rim R (far x) ^ 4) := by rw [cut₁, stay]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left sv (by positivity)
  have two : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  rw [rest, ← hx, norm_mul, mul_pow, Wholeweight.glow_size]
  have p := two (-(Complex.I * K * bend (bar M) x i) * (cut R (far x) : ℂ)) (cut₁ R (far x) * (2 * x i) : ℝ)
  have p₁ : ‖-(Complex.I * K * bend (bar M) x i) * (cut R (far x) : ℂ)‖ ^ 2 = K ^ 2 * cut R (far x) ^ 2 * ‖bend (bar M) x i‖ ^ 2 := by
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have p₂ : ‖((cut₁ R (far x) * (2 * x i) : ℝ) : ℂ)‖ ^ 2 = 4 * (cut₁ R (far x) ^ 2 * x i ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [p₁, p₂] at p
  have q₁ := mul_le_mul_of_nonneg_left B (by positivity : 0 ≤ K ^ 2 * cut R (far x) ^ 2)
  have q₂ := mul_le_mul C X (sq_nonneg _) (by positivity)
  calc _ ≤ bell K M x * (2 * (K ^ 2 * cut R (far x) ^ 2 * ((Fintype.card ι * b) ^ 2 * far x)) + 2 * (4 * (324 / R ^ 4 * (stay R (far x) ^ 4 * rim R (far x) ^ 2) * far x))) := mul_le_mul_of_nonneg_left (by linarith) (bell_pos K M x).le
    _ = _ := by ring

/-- The number of the bounds below: it depends on the number of variables, `R` and the bounds for the width. -/
noncomputable def size (n R μ b : ℝ) : ℝ := (2 * n + n ^ 2 + 1) * ((n * b) ^ 2 / μ + 87 / R ^ 2 + 1 / μ)

section
variable [DecidableEq ι] {K R μ b : ℝ} {M : ι → ι → ℂ}

theorem size_pos (n : ℕ) (R0 : 0 < R) (μ0 : 0 < μ) (b : ℝ) : 0 < size n R μ b := by unfold size; positivity

/-- The rest, squared and added up. -/
theorem rest_mass (K1 : 1 ≤ K) (R0 : 0 < R) (μ0 : 0 < μ) (w : Width μ b M) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) : ∫ q, ‖rest K R M z i q‖ ^ 2 ≤ K * size (Fintype.card ι) R μ b * mass K R M := by
  have K0 : 0 < K := by linarith
  have s := spread K0.le R0 w.even w.low μ0.le
  have Y0 := reach_nonneg K R M
  have X0 := edge_nonneg K R M
  have m0 := mass_pos K R0 M
  have i₁ := ((reach_fits K R0 M).comp_sub_right z.1).const_mul (2 * K ^ 2 * (Fintype.card ι * b) ^ 2)
  have i₂ := ((edge_fits K R0 M).comp_sub_right z.1).const_mul (2592 / R ^ 4)
  have h := integral_mono (fits z.1 ((rest_cont K R M z i).norm.pow 2) fun q hq => by rw [rest_out R0 K M z i hq.le]; simp) (i₁.add i₂) fun q => rest_le w z i q
  have e := integral_add i₁ i₂
  simp only [Pi.add_apply, integral_const_mul] at e h
  rw [e, integral_sub_right_eq_self (fun x => far x * cut R (far x) ^ 2 * bell K M x) z.1, integral_sub_right_eq_self (fun x => far x * (stay R (far x) ^ 4 * rim R (far x) ^ 2) * bell K M x) z.1] at h
  refine h.trans ?_
  change 2 * K ^ 2 * (Fintype.card ι * b) ^ 2 * reach K R M + 2592 / R ^ 4 * edge K R M ≤ _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * Fintype.card ι + (Fintype.card ι : ℝ) ^ 2 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at s
  have y : 2 * K * μ * reach K R M ≤ N * mass K R M := le_trans (le_add_of_nonneg_left (by positivity)) s
  have x : 30 / R ^ 2 * edge K R M ≤ N * mass K R M := le_trans (le_add_of_nonneg_right (by positivity)) s
  have y' := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ K * ((Fintype.card ι * b) ^ 2 / μ))
  have x' := mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 87 / R ^ 2)
  have ey : K * ((Fintype.card ι * b) ^ 2 / μ) * (2 * K * μ * reach K R M) = 2 * K ^ 2 * (Fintype.card ι * b) ^ 2 * reach K R M := by field_simp
  have ex : 87 / R ^ 2 * (30 / R ^ 2 * edge K R M) = 2610 / R ^ 4 * edge K R M := by ring
  have gx : 2592 / R ^ 4 * edge K R M ≤ 2610 / R ^ 4 * edge K R M := by gcongr; norm_num
  rw [ey] at y'
  rw [ex] at x'
  have k : 87 / R ^ 2 * (N * mass K R M) ≤ K * (87 / R ^ 2 * (N * mass K R M)) := le_mul_of_one_le_left (by positivity) K1
  have last : 0 ≤ K * (((Fintype.card ι * b) ^ 2 / μ + 87 / R ^ 2 + 1 / μ) * mass K R M) + K * (N * (1 / μ) * mass K R M) := by positivity
  rw [size, ← hN]
  calc _ ≤ K * ((Fintype.card ι * b) ^ 2 / μ) * (N * mass K R M) + K * (87 / R ^ 2 * (N * mass K R M)) := by linarith
    _ ≤ K * ((Fintype.card ι * b) ^ 2 / μ) * (N * mass K R M) + K * (87 / R ^ 2 * (N * mass K R M)) + _ := le_add_of_nonneg_right last
    _ = _ := by ring

/-- One distance from the middle times the packet, squared and added up. -/
theorem step_mass (K0 : 0 < K) (R0 : 0 < R) (μ0 : 0 < μ) (w : Width μ b M) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) : ∫ q, ‖(((q - z.1) i : ℝ) : ℂ) * look K R M z q‖ ^ 2 ≤ size (Fintype.card ι) R μ b / K * mass K R M := by
  have s := spread K0.le R0 w.even w.low μ0.le
  have X0 := edge_nonneg K R M
  have m0 := mass_pos K R0 M
  have c : Continuous fun q => ‖(((q - z.1) i : ℝ) : ℂ) * look K R M z q‖ ^ 2 := by
    have := look_cont K R M z
    have d : Continuous fun q : ι → ℝ => (((q - z.1) i : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_id.sub continuous_const))
    exact (d.mul this).norm.pow 2
  have h := integral_mono (fits z.1 c fun q hq => by rw [look_out R0 K M z hq.le]; simp) ((reach_fits K R0 M).comp_sub_right z.1) fun q => by
    show ‖(((q - z.1) i : ℝ) : ℂ) * look K R M z q‖ ^ 2 ≤ far (q - z.1) * cut R (far (q - z.1)) ^ 2 * bell K M (q - z.1)
    rw [norm_mul, mul_pow, look_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => (q - z.1) i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (mul_nonneg (sq_nonneg _) (bell_pos _ _ _).le)
  rw [integral_sub_right_eq_self (fun x => far x * cut R (far x) ^ 2 * bell K M x) z.1] at h
  refine h.trans ?_
  change reach K R M ≤ _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * Fintype.card ι + (Fintype.card ι : ℝ) ^ 2 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at s
  have y : 2 * K * μ * reach K R M ≤ N * mass K R M := le_trans (le_add_of_nonneg_left (by positivity)) s
  have y' : reach K R M ≤ N * (1 / μ) / K * mass K R M := by
    have := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1 / (K * μ))
    have e : 1 / (K * μ) * (2 * K * μ * reach K R M) = 2 * reach K R M := by field_simp
    have e' : 1 / (K * μ) * (N * mass K R M) = N * (1 / μ) / K * mass K R M := by field_simp
    have := reach_nonneg K R M
    linarith
  refine y'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ K0.le) m0.le)
  rw [size, ← hN]
  have : 0 ≤ (Fintype.card ι * b) ^ 2 / μ + 87 / R ^ 2 := by positivity
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
end

/-- The sum of a product is at most the product of the roots of the sums of the squares. -/
theorem product {f g : (ι → ℝ) → ℂ} (cf : Continuous f) (cg : Continuous g) (i₁ : Integrable fun q => ‖f q‖ ^ 2) (i₂ : Integrable fun q => ‖g q‖ ^ 2) {A B : ℝ} (A0 : 0 < A) (B0 : 0 < B) (hf : ∫ q, ‖f q‖ ^ 2 ≤ A ^ 2) (hg : ∫ q, ‖g q‖ ^ 2 ≤ B ^ 2) :
    Integrable (fun q => f q * g q) ∧ ‖∫ q, f q * g q‖ ≤ A * B := by
  have i := (i₁.const_mul (B / A / 2)).add (i₂.const_mul (A / B / 2))
  have p : ∀ q, ‖f q * g q‖ ≤ B / A / 2 * ‖f q‖ ^ 2 + A / B / 2 * ‖g q‖ ^ 2 := fun q => by
    rw [norm_mul]
    have : B / A / 2 * ‖f q‖ ^ 2 + A / B / 2 * ‖g q‖ ^ 2 - ‖f q‖ * ‖g q‖ = (B * ‖f q‖ - A * ‖g q‖) ^ 2 / (2 * A * B) := by field_simp; ring
    have : 0 ≤ (B * ‖f q‖ - A * ‖g q‖) ^ 2 / (2 * A * B) := by positivity
    linarith
  refine ⟨i.mono' (cf.mul cg).aestronglyMeasurable (.of_forall p), (norm_integral_le_of_norm_le i (.of_forall p)).trans ?_⟩
  have e := integral_add (i₁.const_mul (B / A / 2)) (i₂.const_mul (A / B / 2))
  simp only [integral_const_mul] at e
  refine e.trans_le ?_
  have a := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ B / A / 2)
  have b := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ A / B / 2)
  have e : B / A / 2 * A ^ 2 + A / B / 2 * B ^ 2 = A * B := by field_simp; ring
  linarith

/-- How far two starts are from each other, squared: places and momenta count alike. -/
noncomputable def apart (z z' : (ι → ℝ) × (ι → ℝ)) : ℝ := far (z.1 - z'.1) + far (z.2 - z'.2)

theorem apart_comm (z z' : (ι → ℝ) × (ι → ℝ)) : apart z z' = apart z' z := by
  simp only [apart, far, Pi.sub_apply]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- What two packets have in common: the sum of the conjugate of the one times the other. -/
noncomputable def common (K R : ℝ) (M M' : ι → ι → ℂ) (z z' : (ι → ℝ) × (ι → ℝ)) : ℂ := ∫ q, look K R M z q * (starRingEnd ℂ) (look K R M' z' q)

section
variable [DecidableEq ι] {K R μ b : ℝ} {M M' : ι → ι → ℂ}

omit [DecidableEq ι] in
theorem conj_fits {f : (ι → ℝ) → ℂ} (i : Integrable fun q => ‖f q‖ ^ 2) : Integrable fun q => ‖(starRingEnd ℂ) (f q)‖ ^ 2 := by simpa only [RCLike.norm_conj] using i

theorem root_sq {t : ℝ} (h : 0 ≤ t) {m : ℝ} (m0 : 0 ≤ m) : (√t * √m) ^ 2 = t * m := by rw [mul_pow, Real.sq_sqrt h, Real.sq_sqrt m0]

/-- Packets at different places. -/
theorem places (K0 : 0 < K) (R0 : 0 < R) (μ0 : 0 < μ) (w : Width μ b M) (w' : Width μ b M') (z z' : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    |(z.1 - z'.1) i| * ‖common K R M M' z z'‖ ≤ 2 * √(size (Fintype.card ι) R μ b / K) * (√(mass K R M) * √(mass K R M')) := by
  have m0 := mass_pos K R0 M
  have m0' := mass_pos K R0 M'
  have S0 := div_pos (size_pos (Fintype.card ι) R0 μ0 b) K0
  have d : ∀ a : ι → ℝ, Continuous fun q : ι → ℝ => (((q - a) i : ℝ) : ℂ) := fun a => Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_id.sub continuous_const))
  have cu := look_cont K R M z
  have cv := look_cont K R M' z'
  have cv' : Continuous fun q => (starRingEnd ℂ) (look K R M' z' q) := Complex.continuous_conj.comp cv
  have f : ∀ (N : ι → ι → ℂ) (y : (ι → ℝ) × (ι → ℝ)), Integrable fun q => ‖(((q - y.1) i : ℝ) : ℂ) * look K R N y q‖ ^ 2 := fun N y =>
    fits y.1 (((d y.1).mul (look_cont K R N y)).norm.pow 2) fun q hq => by rw [look_out R0 K N y hq.le]; simp
  obtain ⟨i₁, h₁⟩ := product ((d z.1).mul cu) cv' (f M z) (conj_fits (look_fits R0 K M' z')) (A := √(size (Fintype.card ι) R μ b / K) * √(mass K R M)) (B := √(mass K R M')) (by positivity) (by positivity)
    (by rw [root_sq S0.le m0.le]; exact step_mass K0 R0 μ0 w z i) (by simp only [RCLike.norm_conj]; rw [look_mass, Real.sq_sqrt m0'.le])
  obtain ⟨i₂, h₂⟩ := product cu (Complex.continuous_conj.comp ((d z'.1).mul cv)) (look_fits R0 K M z) (conj_fits (f M' z')) (A := √(mass K R M)) (B := √(size (Fintype.card ι) R μ b / K) * √(mass K R M')) (by positivity) (by positivity)
    (by rw [look_mass, Real.sq_sqrt m0.le]) (by simp only [comp_apply, RCLike.norm_conj]; rw [root_sq S0.le m0'.le]; exact step_mass K0 R0 μ0 w' z' i)
  have e : (((z.1 - z'.1) i : ℝ) : ℂ) * common K R M M' z z' = (∫ q, look K R M z q * (starRingEnd ℂ) ((((q - z'.1) i : ℝ) : ℂ) * look K R M' z' q)) - ∫ q, (((q - z.1) i : ℝ) : ℂ) * look K R M z q * (starRingEnd ℂ) (look K R M' z' q) := by
    rw [common, ← integral_const_mul]
    refine Eq.trans ?_ (integral_sub i₂ i₁)
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, e]
  refine (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  ring

/-- Packets with different momenta. -/
theorem momenta (K1 : 1 ≤ K) (R0 : 0 < R) (μ0 : 0 < μ) (w : Width μ b M) (w' : Width μ b M') (z z' : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    |(z.2 - z'.2) i| * ‖common K R M M' z z'‖ ≤ 2 * √(size (Fintype.card ι) R μ b / K) * (√(mass K R M) * √(mass K R M')) := by
  have K0 : 0 < K := by linarith
  have m0 := mass_pos K R0 M
  have m0' := mass_pos K R0 M'
  have S0 := size_pos (Fintype.card ι) R0 μ0 b
  have KS := mul_pos K0 S0
  have cu := look_cont K R M z
  have cv := look_cont K R M' z'
  have cr := rest_cont K R M z i
  have cr' := rest_cont K R M' z' i
  have cv' : Continuous fun q => (starRingEnd ℂ) (look K R M' z' q) := Complex.continuous_conj.comp cv
  have f : ∀ (N : ι → ι → ℂ) (y : (ι → ℝ) × (ι → ℝ)), Integrable fun q => ‖rest K R N y i q‖ ^ 2 := fun N y =>
    fits y.1 ((rest_cont K R N y i).norm.pow 2) fun q hq => by rw [rest_out R0 K N y i hq.le]; simp
  obtain ⟨i₁, h₁⟩ := product cr cv' (f M z) (conj_fits (look_fits R0 K M' z')) (A := √(K * size (Fintype.card ι) R μ b) * √(mass K R M)) (B := √(mass K R M')) (by positivity) (by positivity)
    (by rw [root_sq KS.le m0.le]; exact rest_mass K1 R0 μ0 w z i) (by simp only [RCLike.norm_conj]; rw [look_mass, Real.sq_sqrt m0'.le])
  obtain ⟨i₂, h₂⟩ := product cu (Complex.continuous_conj.comp cr') (look_fits R0 K M z) (conj_fits (f M' z')) (A := √(mass K R M)) (B := √(K * size (Fintype.card ι) R μ b) * √(mass K R M')) (by positivity) (by positivity)
    (by rw [look_mass, Real.sq_sqrt m0.le]) (by simp only [comp_apply, RCLike.norm_conj]; rw [root_sq KS.le m0'.le]; exact rest_mass K1 R0 μ0 w' z' i)
  have i₀ : Integrable fun q => look K R M z q * (starRingEnd ℂ) (look K R M' z' q) :=
    (product cu cv' (look_fits R0 K M z) (conj_fits (look_fits R0 K M' z')) (A := √(mass K R M)) (B := √(mass K R M')) (by positivity) (by positivity) (by rw [look_mass, Real.sq_sqrt m0.le]) (by simp only [RCLike.norm_conj]; rw [look_mass, Real.sq_sqrt m0'.le])).1
  have sv : Slope (along i) (fun q => (starRingEnd ℂ) (look K R M' z' q)) fun q => (starRingEnd ℂ) (-(Complex.I * K * z'.2 i) * look K R M' z' q + rest K R M' z' i q) := fun q =>
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (look_slope K R w'.even z' i q))
  have zero := no_slope (Wholeweight.ball_compact R z.1) (e := along i) (f := fun q => look K R M z q * (starRingEnd ℂ) (look K R M' z' q))
    (f' := fun q => (-(Complex.I * K * z.2 i) * look K R M z q + rest K R M z i q) * (starRingEnd ℂ) (look K R M' z' q) + look K R M z q * (starRingEnd ℂ) (-(Complex.I * K * z'.2 i) * look K R M' z' q + rest K R M' z' i q))
    (cu.mul cv') ((((continuous_const.mul cu).add cr).mul cv').add (cu.mul (Complex.continuous_conj.comp ((continuous_const.mul cv).add cr'))))
    (fun q hq => by beta_reduce; rw [look_out R0 K M z (not_le.mp hq).le, zero_mul]) (fun q hq => by beta_reduce; rw [look_out R0 K M z (not_le.mp hq).le, rest_out R0 K M z i (not_le.mp hq).le]; simp) fun q => by
      have := (look_slope K R w.even z i q).mul (sv q)
      simpa only [zero_smul, add_zero] using this
  have e : Complex.I * K * (((z.2 - z'.2) i : ℝ) : ℂ) * common K R M M' z z' = (∫ q, rest K R M z i q * (starRingEnd ℂ) (look K R M' z' q)) + ∫ q, look K R M z q * (starRingEnd ℂ) (rest K R M' z' i q) := by
    have a := integral_sub (i₁.add i₂) (i₀.const_mul (Complex.I * K * (((z.2 - z'.2) i : ℝ) : ℂ)))
    have a' := integral_add i₁ i₂
    simp only [Pi.add_apply, comp_apply, integral_const_mul] at a a'
    rw [a', ← common] at a
    refine (sub_eq_zero.mp (a.symm.trans (Eq.trans ?_ zero))).symm
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, Pi.sub_apply, Complex.ofReal_sub]
    ring
  have n : K * (|(z.2 - z'.2) i| * ‖common K R M M' z z'‖) ≤ 2 * √(K * size (Fintype.card ι) R μ b) * (√(mass K R M) * √(mass K R M')) := by
    have n' := congrArg norm e
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos K0] at n'
    rw [← mul_assoc, n']
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have r : √(K * size (Fintype.card ι) R μ b) = K * √(size (Fintype.card ι) R μ b / K) := by
    rw [← Real.sqrt_sq K0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K0.le]
    congr 1
    field_simp
  rw [r] at n
  refine le_of_mul_le_mul_left (n.trans_eq ?_) K0
  ring

/-- **Packets at different starts have little in common.** -/
theorem little (K1 : 1 ≤ K) (R0 : 0 < R) (μ0 : 0 < μ) (w : Width μ b M) (w' : Width μ b M') (z z' : (ι → ℝ) × (ι → ℝ)) :
    apart z z' * ‖common K R M M' z z'‖ ^ 2 ≤ 8 * Fintype.card ι * size (Fintype.card ι) R μ b / K * (mass K R M * mass K R M') := by
  have K0 : 0 < K := by linarith
  have m0 := (mass_pos K R0 M).le
  have m0' := (mass_pos K R0 M').le
  have S0 := (div_pos (size_pos (Fintype.card ι) R0 μ0 b) K0).le
  have e : (2 * √(size (Fintype.card ι) R μ b / K) * (√(mass K R M) * √(mass K R M'))) ^ 2 = 4 * (size (Fintype.card ι) R μ b / K) * (mass K R M * mass K R M') := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt S0, Real.sq_sqrt m0, Real.sq_sqrt m0']; ring
  have one : ∀ x : ι → ℝ, (∀ i, |x i| * ‖common K R M M' z z'‖ ≤ 2 * √(size (Fintype.card ι) R μ b / K) * (√(mass K R M) * √(mass K R M'))) → far x * ‖common K R M M' z z'‖ ^ 2 ≤ Fintype.card ι * (4 * (size (Fintype.card ι) R μ b / K) * (mass K R M * mass K R M')) := fun x h => by
    rw [far, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    have := pow_le_pow_left₀ (by positivity) (h i) 2
    rwa [e, mul_pow, sq_abs] at this
  have a := one _ (places K0 R0 μ0 w w' z z')
  have b := one _ (momenta K1 R0 μ0 w w' z z')
  rw [apart, add_mul]
  refine (add_le_add a b).trans_eq ?_
  ring
end

#print axioms stay_nonneg
#print axioms rim_nonneg
#print axioms rim_cont
#print axioms stay_cont
#print axioms cut_stay
#print axioms stay_out
#print axioms stay_moves
#print axioms bell_pos
#print axioms bell_cont
#print axioms hold_phase
#print axioms hold_bend
#print axioms bend_cont
#print axioms outside
#print axioms fits
#print axioms hold_side
#print axioms flow_slope
#print axioms flow₁_cont
#print axioms flow_cont
#print axioms flow_sum
#print axioms flow_zero
#print axioms powers
#print axioms mass_cont
#print axioms reach_cont
#print axioms edge_cont
#print axioms mass_fits
#print axioms reach_fits
#print axioms edge_fits
#print axioms mass_pos
#print axioms reach_nonneg
#print axioms edge_nonneg
#print axioms spread
#print axioms look_glow
#print axioms look_cont
#print axioms rest_cont
#print axioms look_out
#print axioms rest_out
#print axioms look_sq
#print axioms look_slope
#print axioms look_mass
#print axioms look_fits
#print axioms rest_le
#print axioms size_pos
#print axioms rest_mass
#print axioms step_mass
#print axioms product
#print axioms apart_comm
#print axioms conj_fits
#print axioms root_sq
#print axioms places
#print axioms momenta
#print axioms little
end Separatepackets
