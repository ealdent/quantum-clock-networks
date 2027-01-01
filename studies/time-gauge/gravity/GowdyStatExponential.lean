import GowdyStat

/-! # Exponential concentration for a single repeated radius bit

Derive the Bernoulli exponential moment bound from the curvature of
its log moment-generating function. Factorization uses the actual finite
product measure on full paired configurations.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000

open ADM.Cone.Volume.Read

private def gain (p x : ℝ) := 1-p+p*exp x

private theorem gain_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    0 < gain p x := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [gain]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp') (mul_pos h (exp_pos x))

private theorem gain_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (a : ℝ) :
    gain p a ≤ exp (a*p + a^2/8) := by
  let v := fun x => p*exp x / gain p x
  let f := fun x => x*p+x^2/8-log (gain p x)
  let g := fun x => p+x/4-v x
  have h (x : ℝ) : HasDerivAt (gain p) (p*exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add (1-p)
  have hv (x : ℝ) : HasDerivAt v (v x - (v x)^2) x := by
    have hx := (gain_pos hp hp' x).ne'
    apply (((Real.hasDerivAt_exp x).const_mul p).div (h x) hx).congr_deriv
    dsimp only [v]
    field_simp
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    have hx := hasDerivAt_id' x
    apply (((hx.mul_const p).add ((hx.pow 2).div_const 8)).sub
      ((h x).log (gain_pos hp hp' x).ne')).congr_deriv
    dsimp only [g,v]
    ring
  have hg (x : ℝ) : HasDerivAt g ((v x-1/2)^2) x := by
    apply ((((hasDerivAt_id' x).div_const 4).const_add p).sub (hv x)).congr_deriv
    ring
  have hgm : Monotone g := monotone_of_deriv_nonneg
    (fun x => (hg x).differentiableAt) fun x => (hg x).deriv.symm ▸ sq_nonneg _
  have h0 : g 0 = 0 := by simp [g,v,gain]
  have hfd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have he : f 0 ≤ f a := by
    rcases le_total 0 a with ha|ha
    · have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg
        (convex_Ici _) hfd.continuous.continuousOn hfd.differentiableOn fun x hx => by
          rw [(hf x).deriv,← h0]
          have hx' := interior_subset hx
          exact hgm hx'
      exact hm (show (0 : ℝ) ∈ Ici 0 by simp) ha ha
    · have hm : AntitoneOn f (Iic 0) := antitoneOn_of_deriv_nonpos
        (convex_Iic _) hfd.continuous.continuousOn hfd.differentiableOn fun x hx => by
          rw [(hf x).deriv,← h0]
          have hx' := interior_subset hx
          exact hgm hx'
      exact hm ha (show (0 : ℝ) ∈ Iic 0 by simp) ha
  have hf0 : f 0 = 0 := by simp [f,gain]
  rw [hf0] at he
  exact (log_le_iff_le_exp (gain_pos hp hp' _)).mp (sub_nonneg.mp he)

variable {s t : ℝ} {N : ℕ}

def observeEvent (A : Set Paired) (i : Fin N) : Set (Data N) := {ω | ω i ∈ A}

private def tilt (A : Set Paired) (a : ℝ) (z : Paired) : ℝ :=
  exp (a * A.indicator 1 z)

private theorem tilt_integral {A : Set Paired} (hA : MeasurableSet A) (a : ℝ) :
    Integrable (tilt A a) (bothY s t) ∧
      (∫ z, tilt A a z ∂bothY s t) = gain ((bothY s t).real A) a := by
  letI := bothY_probability s t
  have he : tilt A a = (fun z => 1+(exp a-1)*A.indicator 1 z) := by
    ext z
    by_cases hz : z ∈ A <;> simp [tilt,hz]
  have hi : Integrable (A.indicator (1 : Paired → ℝ)) (bothY s t) :=
    (integrable_const _).indicator hA
  have hj := hi.const_mul (exp a-1)
  rw [he]
  refine ⟨(integrable_const _).add hj,?_⟩
  rw [integral_add (integrable_const _) hj,integral_const_mul,
    integral_indicator_one hA,
    integral_const,measureReal_univ_eq_one,one_smul,gain]
  ring

private def wing (s t : ℝ) (A : Set Paired) (a : ℝ) : Set (Data N) :=
  {ω | (N:ℝ)*(a*(bothY s t).real A + a^2/4) ≤ a*∑ i, Trials.hit (observeEvent A) i ω}

private theorem wing_bound {A : Set Paired} (hA : MeasurableSet A) (a : ℝ) :
    (draws s t N).real (wing s t A a) ≤ exp (-(N:ℝ)*a^2/8) := by
  letI := bothY_probability s t
  let p := (bothY s t).real A
  let m := (N:ℝ)*(a*p+a^2/4)
  let F := fun ω : Data N => ∏ i, tilt A a (ω i)
  have hp : 0 ≤ p := measureReal_nonneg
  have hp' : p ≤ 1 := measureReal_le_one
  obtain ⟨hi,he⟩ := tilt_integral (s := s) (t := t) hA a
  have hF : Integrable F (draws s t N) :=
    Integrable.fintype_prod (f := fun _ : Fin N => tilt A a)
      (μ := fun _ => bothY s t) (fun _ => hi)
  have hpos (ω : Data N) : 0 ≤ F ω := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  have hs' : wing s t A a ⊆ {ω : Data N | exp m ≤ F ω} := by
    intro ω hω
    change exp m ≤ ∏ i, exp (a * Trials.hit (observeEvent A) i ω)
    rw [← exp_sum,← Finset.mul_sum,exp_le_exp]
    exact hω
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpos) hF (exp m)
  have hpow : (∫ ω, F ω ∂draws s t N) = gain p a ^ N := by
    rw [show (∫ ω, F ω ∂draws s t N) = _ from
      integral_fintype_prod_eq_pow (ι := Fin N) (μ := bothY s t) (tilt A a),
      Fintype.card_fin,he]
  refine (measureReal_mono hs').trans ?_
  apply (mul_le_mul_iff_right₀ (exp_pos m)).mp
  refine hm.trans (hpow.le.trans ?_)
  rw [← exp_add,show m+ -(N:ℝ)*a^2/8 = N*(a*p+a^2/8) by unfold m; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (gain_pos hp hp' _).le (gain_bound hp hp' _) N


/-- Hoeffding's two-sided bound for any repeated event. -/
theorem event_concentration (hN : 0 < N) {A : Set Paired} (hA : MeasurableSet A) {η : ℝ} (hη : 0 < η) :
    (draws s t N).real {ω | η < |(bothY s t).real A - Trials.average (observeEvent A) ω|} ≤
      2*exp (-2*N*η^2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : {ω : Data N | η < |(bothY s t).real A - Trials.average (observeEvent A) ω|} ⊆
      wing s t A (-4*η) ∪ wing s t A (4*η) := by
    intro ω hω
    let S := ∑ i, Trials.hit (observeEvent A) i ω
    let p := (bothY s t).real A
    change η < |p-S/N| at hω
    rcases lt_abs.mp hω with h|h
    · left
      have hx : S < (p-η)*N := (div_lt_iff₀ hn).mp (by linarith)
      change (N:ℝ)*((-4*η)*p+(-4*η)^2/4) ≤ -4*η*S
      linarith only [mul_lt_mul_of_pos_left hx hη]
    · right
      have hx : (p+η)*N < S := (lt_div_iff₀ hn).mp (by linarith)
      change (N:ℝ)*((4*η)*p+(4*η)^2/4) ≤ 4*η*S
      linarith only [mul_lt_mul_of_pos_left hx hη]
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  refine add_le_add ((wing_bound hA _).trans_eq ?_)
    ((wing_bound hA _).trans_eq ?_) <;> congr 1 <;> ring


/-- Hoeffding's two-sided bound for one harmonic of the scaled ensemble. -/
theorem concentration (hs : 0 < s) (ht : 0 < t) (hN : 0 < N) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    (draws s t N).real {ω | η < |signal s t n - Trials.average (events n) ω|} ≤
      2*exp (-2*N*η^2) := by
  rw [← hit_probability hs ht]
  exact event_concentration hN (hit_measurable n) hη

variable {δ ρ : ℝ} {K : Set ℝ} {T : Test}

theorem Test.Accurate.exponential {D : T.Counts N → ℚ} (ha : T.Accurate s K δ D)
    (hs : 0 < s) (ht : 0 < t) (hK : t ∈ K) (hN : 0 < N) :
    (draws s t N).real (T.failure D t δ) ≤
      2*T.modes.card*exp (-2*N*(T.tol:ℝ)^2) := by
  refine (ha.union_bound hK (fun n _ => concentration hs ht hN n T.tol_pos)).trans_eq ?_
  ring

theorem Test.Accurate.log_budget {D : T.Counts N → ℚ} (ha : T.Accurate s K δ D)
    (hs : 0 < s) (ht : 0 < t) (hK : t ∈ K) (hN : 0 < N) (hρ : 0 < ρ)
    (hn : log (2*T.modes.card / ρ) / (2*(T.tol:ℝ)^2) ≤ (N:ℝ)) :
    (draws s t N).real (T.failure D t δ) ≤ ρ := by
  refine (ha.exponential hs ht hK hN).trans ?_
  by_cases hm : T.modes.card = 0
  · simpa [hm] using hρ.le
  have hp : (0:ℝ) < T.modes.card := by exact_mod_cast Nat.pos_of_ne_zero hm
  have he := T.tol_pos
  have hx := (log_le_iff_le_exp (by positivity : (0:ℝ) < 2*T.modes.card/ρ)).mp
    ((div_le_iff₀ (by positivity)).mp hn)
  rw [show -2*(N:ℝ)*(T.tol:ℝ)^2 = -(N*(2*(T.tol:ℝ)^2)) by ring,
    exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr ((div_le_iff₀ hρ).mp hx |>.trans_eq (mul_comm _ _))

/-- One fixed list of modes for all sample sizes, with exponential error. -/
theorem exponential_reading (hs : 0 < s) (hinj : Separates s)
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) (hd : 0 < δ) :
    ∃ T : Test, ∀ N : ℕ, 0 < N → ∃ D : T.Counts N → ℚ, ∀ t ∈ K,
      (draws s t N).real (T.failure D t δ) ≤
        2*T.modes.card*exp (-2*N*(T.tol:ℝ)^2) := by
  obtain ⟨T,hT⟩ := finite_test hs hinj hK hk (half_pos hd)
  refine ⟨T,fun N hN => ?_⟩
  obtain ⟨D,hD⟩ := hT.table hd N
  exact ⟨D,fun t ht => hD.exponential hs (hk ht) ht hN⟩

#print axioms event_concentration
#print axioms concentration
#print axioms Test.Accurate.exponential
#print axioms Test.Accurate.log_budget
#print axioms exponential_reading
end ADM.Gowdy.UV.Stat
