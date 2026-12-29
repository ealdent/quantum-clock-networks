import Packets
import Duration
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- A closed universe. Its size begins at zero, grows, and shrinks to zero again. How long is there time in it? -/
namespace Lifetime
open Kasner MeasureTheory Filter Metric Flight Founded Curved Spans Solved Generate Stretched Packets HowLong Typical Bare Beats Chance Returns Untold Duration
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

theorem share_one {n : ℕ} {x : I → ℝ} (h : ‖x‖ ≤ ((n : ℝ) + 1) / 2) : share n x = 1 := table_one fun i => by
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show |((n : ℝ) + 1)⁻¹ * x i| ≤ 1 / 2
  rw [abs_mul, abs_of_pos (inv_pos.mpr n0), ← div_eq_inv_mul, div_le_iff₀ n0]
  have := (norm_le_pi_norm x i).trans h
  rw [Real.norm_eq_abs] at this
  linarith

theorem share_zero {n : ℕ} {x : I → ℝ} (h : (n : ℝ) + 1 < ‖x‖) : share n x = 0 := by
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨i, hi⟩ : ∃ i, (n : ℝ) + 1 < ‖x i‖ := by
    by_contra q; push_neg at q
    exact absurd ((pi_norm_le_iff_of_nonneg n0.le).mpr q) (not_le.mpr h)
  refine Mass.table_zero (k := i) ?_
  show 1 ≤ |((n : ℝ) + 1)⁻¹ * x i|
  rw [abs_mul, abs_of_pos (inv_pos.mpr n0), ← div_eq_inv_mul, le_div_iff₀ n0, one_mul]
  exact hi.le

/-- The packets themselves are states of the universe. -/
theorem packets [CompleteSpace J] (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) : ∃ p : (I → ℂ) → J, ∀ z, Tendsto (fun n => j (kept z n)) atTop (𝓝 (p z)) := by
  suffices h : ∀ z, ∃ x, Tendsto (fun n => j (kept z n)) atTop (𝓝 x) from ⟨fun z => (h z).choose, fun z => (h z).choose_spec⟩
  intro z
  obtain ⟨K, K0, hK⟩ := tail I
  let G := Real.exp (Fintype.card I * (5 / 2 * (∑ i, ‖z i‖) ^ 2))
  have hG := packet_le (z := z) (ρ := ∑ i, ‖z i‖) fun i => Finset.single_le_sum (f := fun i => ‖z i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have G0 : 0 < G := Real.exp_pos _
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N => 32 * 4 * G / ((N : ℝ) + 1) * K) (fun n m N hn hm => ?_) ?_)
  · rw [j.dist_map, dist_eq_norm]
    have N0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    refine hK _ _ (by positivity) fun x => ?_
    rw [sub_at, kept_at, kept_at, ← sub_mul]
    rcases le_or_gt ‖x‖ (((N : ℝ) + 1) / 2) with h | h
    · rw [share_one (n := n) (by linarith), share_one (n := m) (by linarith), sub_self, zero_mul, norm_zero]; positivity
    · have a : ‖share n x - share m x‖ ≤ 2 := (norm_sub_le _ _).trans (by have := table_le ((((n : ℝ) + 1)⁻¹) • x); have := table_le ((((m : ℝ) + 1)⁻¹) • x); unfold share; linarith)
      have u : Real.exp (-(‖x‖ ^ 2 / 8)) = Real.exp (-(‖x‖ ^ 2 / 16)) * Real.exp (-(‖x‖ ^ 2 / 16)) := by rw [← Real.exp_add]; congr 1; ring
      have b : Real.exp (-(‖x‖ ^ 2 / 16)) ≤ 16 * 4 / ((N : ℝ) + 1) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        have h1 : ‖x‖ ^ 2 / 16 + 1 ≤ Real.exp (‖x‖ ^ 2 / 16) := Real.add_one_le_exp _
        refine le_trans ?_ h1
        nlinarith [sq_nonneg (‖x‖ - 2)]
      rw [norm_mul]
      calc _ ≤ 2 * (G * (Real.exp (-(‖x‖ ^ 2 / 16)) * Real.exp (-(‖x‖ ^ 2 / 16)))) := by rw [← u]; exact mul_le_mul a (hG x) (norm_nonneg _) zero_le_two
        _ ≤ 2 * (G * (16 * 4 / ((N : ℝ) + 1) * Real.exp (-(‖x‖ ^ 2 / 16)))) := by gcongr
        _ = _ := by ring
  · have := (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (32 * 4 * G * K)
    rw [mul_zero] at this
    exact this.congr fun n => by ring

section apart
variable {p : (I → ℂ) → J} (hp : ∀ z, Tendsto (fun n => j (kept z n)) atTop (𝓝 (p z)))

include hp in
/-- A sum of packets that is zero as a state is zero at every place. -/
theorem places {κ : Type*} [Fintype κ] {z : κ → I → ℂ} {c : κ → ℂ} (h : ∑ k, c k • p (z k) = 0) (x : I → ℝ) : ∑ k, c k * packet (z k) x = 0 := by
  let H : (I → ℝ) → ℂ := fun x => ∑ k, c k * packet (z k) x
  have cH : Continuous H := continuous_finset_sum _ fun k _ => continuous_const.mul (packet_smooth (z k) (m := 0)).continuous
  have l : Tendsto (fun n => ‖cut n cH‖) atTop (𝓝 0) := by
    have := (tendsto_finset_sum Finset.univ fun k _ => (hp (z k)).const_smul (c k)).norm
    rw [h, norm_zero] at this
    refine this.congr fun n => ?_
    rw [← j.norm_map]
    simp only [← map_smul]
    rw [← map_sum]
    congr 2
    refine Kasner.ext fun x => ?_
    have s : ∀ F : Finset κ, (∑ k ∈ F, c k • kept (z k) n) x = ∑ k ∈ F, c k * (share n x * packet (z k) x) := fun F => by
      classical
      induction F using Finset.induction_on with
      | empty => rfl
      | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_at, ih]; rfl
    rw [s]
    show _ = share n x * ∑ k, _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * ‖x‖)
  have z0 : cut m cH = 0 := by
    refine norm_le_zero_iff.mp (ge_of_tendsto l ?_)
    filter_upwards [eventually_ge_atTop (2 * m + 1)] with n hn
    rw [← one_mul ‖cut n cH‖]
    refine Kasner.bound zero_le_one fun y => ?_
    rw [one_mul, cut_at, cut_at, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    show ‖share m y‖ ≤ ‖share n y‖
    rcases le_or_gt ‖y‖ ((m : ℝ) + 1) with q | q
    · have : (2 * m + 1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [share_one (n := n) (by linarith), norm_one]; exact table_le _
    · rw [share_zero q, norm_zero]; exact norm_nonneg _
  have := congrArg (fun f : State (volume : Measure (I → ℝ)) => f x) z0
  have e : share m x * H x = 0 := this
  rwa [share_one (by linarith), one_mul] at e

variable [DecidableEq I] (i₀ : I)

/-- The exponential functions, as maps that turn sums into products. -/
noncomputable def ex (ζ : ℂ) : Multiplicative ℝ →* ℂ where
  toFun s := Complex.exp (ζ * (Multiplicative.toAdd s : ℝ))
  map_one' := by simp
  map_mul' s t := by rw [toAdd_mul, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem ex_inj : Function.Injective ex := fun a b h => by
  have d : ∀ ζ : ℂ, HasDerivAt (fun s : ℝ => Complex.exp (ζ * (s : ℝ))) ζ 0 := fun ζ => by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul ζ).cexp
    simpa using this
  have e : (fun s : ℝ => Complex.exp (a * (s : ℝ))) = fun s : ℝ => Complex.exp (b * (s : ℝ)) := funext fun s => DFunLike.congr_fun h (Multiplicative.ofAdd s)
  exact (d a).unique (e ▸ d b)

include hp in
/-- **Packets with different middles are independent.** -/
theorem free {κ : Type*} [Fintype κ] {ζ : κ → ℂ} (inj : Function.Injective ζ) {c : κ → ℂ} (h : ∑ k, c k • p (Pi.single i₀ (ζ k)) = 0) (k : κ) : c k = 0 := by
  have q : ∀ (ζ : ℂ) (s : ℝ), packet (Pi.single i₀ ζ) (Pi.single i₀ s) = Complex.exp (-(s : ℂ) ^ 2 / 4) * (Complex.exp (-(ζ ^ 2 / 2)) * Complex.exp (ζ * s)) := fun ζ s => by
    unfold packet
    rw [Finset.sum_eq_single i₀ (fun i _ ne => by simp [Pi.single_eq_of_ne ne]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, Pi.single_eq_same, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have li := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp (fun k => ex (ζ k)) (ex_inj.comp inj)
  have := Fintype.linearIndependent_iff.mp li (fun k => c k * Complex.exp (-(ζ k ^ 2 / 2))) (funext fun s => by
    have a := places hp h (Pi.single i₀ (Multiplicative.toAdd s))
    simp only [q] at a
    have b : Complex.exp (-((Multiplicative.toAdd s : ℝ) : ℂ) ^ 2 / 4) * ∑ k, c k * (Complex.exp (-(ζ k ^ 2 / 2)) * Complex.exp (ζ k * (Multiplicative.toAdd s : ℝ))) = 0 := by
      rw [Finset.mul_sum, ← a]; exact Finset.sum_congr rfl fun k _ => by ring
    have := (mul_eq_zero.mp b).resolve_left (Complex.exp_ne_zero _)
    rw [Finset.sum_apply]
    show _ = (0 : ℂ)
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    show c k * _ * Complex.exp (ζ k * (Multiplicative.toAdd s : ℝ)) = _; ring) k
  exact (mul_eq_zero.mp this).resolve_right (Complex.exp_ne_zero _)

/-- A packet together with its mirror image. -/
noncomputable def pair (p : (I → ℂ) → J) (ε ζ : ℂ) : J := p (Pi.single i₀ ζ) + ε • p (Pi.single i₀ (-ζ))

include hp in
theorem free' {κ : Type*} [Fintype κ] {ζ : κ → ℂ} (inj : Function.Injective fun k => ζ k ^ 2) (ne : ∀ k, ζ k ≠ 0) (ε : ℂ) {c : κ → ℂ} (h : ∑ k, c k • pair i₀ p ε (ζ k) = 0) (k : κ) : c k = 0 := by
  have a := free hp i₀ (κ := κ ⊕ κ) (ζ := Sum.elim ζ fun k => -ζ k) (c := Sum.elim c fun k => c k * ε) (by
    have two : ∀ k l, ζ k ≠ -ζ l := fun k l e => by
      have q : k = l := inj (by show ζ k ^ 2 = ζ l ^ 2; rw [e, neg_sq])
      rw [q] at e
      exact ne l (by have : 2 * ζ l = 0 := by linear_combination e
                     simpa using this)
    rintro (k | k) (l | l) e
    · exact congrArg Sum.inl (inj (congrArg (· ^ 2) e))
    · exact absurd e (two k l)
    · exact absurd e.symm (two l k)
    · exact congrArg Sum.inr (inj (congrArg (· ^ 2) (neg_injective e)))) (by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    show c k • p _ + (c k * ε) • p _ = c k • (p _ + ε • p _)
    rw [smul_add, smul_smul]; rfl) (Sum.inl k)
  exact a

end apart

section turned

/-- The mirror image of the quantities: each keeps its sign or changes it. -/
def turned (s : I → ℝ) (x : I → ℝ) : I → ℝ := fun i => s i * x i

variable {s : I → ℝ} (s2 : ∀ i, s i * s i = 1)

include s2 in
omit [Fintype I] in
theorem turned_twice (x : I → ℝ) : turned s (turned s x) = x := funext fun i => by show s i * (s i * x i) = x i; rw [← mul_assoc, s2, one_mul]

omit [Fintype I] in
theorem turned_cont : Continuous (turned s) := by unfold turned; fun_prop

/-- The mirror image as a map without tears. -/
def mirrored : (I → ℝ) ≃ₜ (I → ℝ) where
  toFun := turned s
  invFun := turned s
  left_inv := turned_twice s2
  right_inv := turned_twice s2
  continuous_toFun := turned_cont
  continuous_invFun := turned_cont

include s2 in
theorem turned_keeps : MeasurePreserving (turned s) (volume : Measure (I → ℝ)) volume := volume_preserving_pi (f := fun i (x : ℝ) => s i * x) fun i => by
  have n : s i ≠ 0 := fun h => by have := s2 i; rw [h, mul_zero] at this; exact zero_ne_one this
  refine ⟨measurable_const_mul (s i), ?_⟩
  have a : |(s i)⁻¹| = 1 := by rcases mul_self_eq_one_iff.mp (s2 i) with h | h <;> rw [h] <;> norm_num
  have := Real.map_volume_mul_left n
  rwa [a, ENNReal.ofReal_one, one_smul] at this

/-- The mirror image of a state. -/
def flip : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] State (volume : Measure (I → ℝ)) where
  toFun f := ⟨fun x => f (turned s x), f.2.1.comp turned_cont, f.2.2.comp_homeomorph (mirrored s2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Kasner.sq, Kasner.sq]
    exact (turned_keeps s2).integral_comp (mirrored s2).measurableEmbedding fun x => ‖f x‖ ^ 2

theorem flip_at (f : State (volume : Measure (I → ℝ))) (x : I → ℝ) : flip s2 f x = f (turned s x) := rfl

theorem flip_twice (f : State (volume : Measure (I → ℝ))) : flip s2 (flip s2 f) = f := Kasner.ext fun x => by rw [flip_at, flip_at, turned_twice s2]

theorem flip_kept (z : I → ℂ) (n : ℕ) : flip s2 (kept z n) = kept (fun i => z i * s i) n := Kasner.ext fun x => by
  rw [flip_at, kept_at, kept_at]
  congr 1
  · unfold share Mass.table
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : (((n : ℝ) + 1)⁻¹ • turned s x) i = s i * (((n : ℝ) + 1)⁻¹ • x) i := by show _ * (s i * x i) = s i * (_ * x i); ring
    rw [e]; unfold Mass.plateau
    rw [mul_pow, pow_two (s i), s2, one_mul]
  · unfold packet
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (s i : ℂ) * s i = 1 := by rw [← Complex.ofReal_mul, s2, Complex.ofReal_one]
    show -((s i * x i : ℝ) : ℂ) ^ 2 / 4 + z i * ((s i * x i : ℝ) : ℂ) - z i ^ 2 / 2 = _
    push_cast
    linear_combination (-(x i : ℂ) ^ 2 / 4 + z i ^ 2 / 2) * e

end turned

section law
variable [DecidableEq I] {w : I → ℝ} {E : ℝ} {V : ℝ → J →ₗᵢ[ℂ] J}

theorem fading (C t : ℝ) : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) * t) atTop (𝓝 0) := by
  have := (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (C * t)
  rw [mul_zero] at this
  exact this.congr fun n => by ring

omit [DecidableEq I] in
/-- A plane wave under the bell curve is a packet. -/
theorem wave_kept (k : I → ℝ) (n : ℕ) : cut n ((plane_cont k).mul bell_cont) = Complex.exp (∑ i, -((k i : ℂ) ^ 2 / 2)) • kept (fun i => Complex.I * k i) n := Kasner.ext fun x => by
  rw [smul_at, kept_at, cut_at]
  show share n x * (plane k x * bell x) = _
  unfold plane bell packet
  rw [Complex.ofReal_exp, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination ((k i : ℂ) ^ 2 / 2) * Complex.I_sq

omit [DecidableEq I] in
/-- What is known on packets is known on all states. -/
theorem all {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] (A : State (volume : Measure (I → ℝ)) →ₗ[ℂ] N) {L : ℝ} (L0 : 0 ≤ L) (hA : ∀ f, ‖A f‖ ≤ L * ‖f‖) (h : ∀ z : I → ℂ, Tendsto (fun n => A (kept z n)) atTop (𝓝 0)) (f : State (volume : Measure (I → ℝ))) : A f = 0 :=
  kills A L0 hA (fun k => by
    have := (h fun i => Complex.I * k i).const_smul (Complex.exp (∑ i, -((k i : ℂ) ^ 2 / 2)))
    rw [smul_zero] at this
    exact this.congr fun n => by rw [wave_kept, map_smul]) f

/-- **After the time `t` the universe is its own mirror image**, if in this time every quantity has gone round its circle once, or half way round, or a multiple of this. -/
theorem image (e : Energy j (rule w (pull w E)) V) {t : ℝ} (t0 : 0 ≤ t) {s : I → ℝ} (s2 : ∀ i, s i * s i = 1) (hs : ∀ i, phase (t * w i) = s i) (f : State (volume : Measure (I → ℝ))) : V t (j f) = phase (t * rest w E) • j (flip s2 f) := by
  let A : State (volume : Measure (I → ℝ)) →ₗ[ℂ] J := (V t).toLinearMap ∘ₗ j.toLinearMap - phase (t * rest w E) • (j.toLinearMap ∘ₗ (flip s2).toLinearMap)
  refine sub_eq_zero.mp (all A zero_le_two (fun f => ?_) (fun z => ?_) f)
  · show ‖V t (j f) - phase _ • j (flip s2 f)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, phase_norm, (V t).norm_map, j.norm_map, j.norm_map, (flip s2).norm_map]; linarith
  · obtain ⟨C, hC⟩ := follows e z
    refine squeeze_zero_norm (fun n => ?_) (fading C t)
    have q := hC n t t0
    have r : (fun i => z i * s i) = spun w z t := funext fun i => by unfold spun; rw [hs]
    show ‖V t (j _) - phase _ • j (flip s2 _)‖ ≤ _
    rw [flip_kept, r]; exact q

/-- **There is only one energy operator** for this constraint. -/
theorem only (dense : DenseRange j) (e : Energy j (rule w (pull w E)) V) {V' : ℝ → J →ₗᵢ[ℂ] J} (e' : Energy j (rule w (pull w E)) V') (t : ℝ) (x : J) : V t x = V' t x := by
  have pos : ∀ t, 0 ≤ t → ∀ x, V t x = V' t x := fun t t0 => by
    refine congrFun (dense.equalizer (V t).continuous (V' t).continuous (funext fun f => ?_))
    let A : State (volume : Measure (I → ℝ)) →ₗ[ℂ] J := (V t).toLinearMap ∘ₗ j.toLinearMap - (V' t).toLinearMap ∘ₗ j.toLinearMap
    refine sub_eq_zero.mp (all A zero_le_two (fun f => ?_) (fun z => ?_) f)
    · show ‖V t (j f) - V' t (j f)‖ ≤ _
      refine (norm_sub_le _ _).trans ?_
      rw [(V t).norm_map, (V' t).norm_map, j.norm_map]; linarith
    · obtain ⟨C, hC⟩ := follows e z
      obtain ⟨C', hC'⟩ := follows e' z
      have := (fading C t).add (fading C' t)
      rw [add_zero] at this
      refine squeeze_zero_norm (fun n => ?_) this
      show ‖V t (j _) - V' t (j _)‖ ≤ _
      have a := hC n t t0
      have b := hC' n t t0
      rw [norm_sub_rev] at b
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a b)
  rcases le_total 0 t with h | h
  · exact pos t h x
  · refine (V' (-t)).injective ?_
    rw [← e'.add, neg_add_cancel, e'.none, ← pos (-t) (by linarith), ← e.add, neg_add_cancel, e.none]

/-- The packets go round. -/
theorem goes (e : Energy j (rule w (pull w E)) V) {p : (I → ℂ) → J} (hp : ∀ z, Tendsto (fun n => j (kept z n)) atTop (𝓝 (p z))) (z : I → ℂ) {t : ℝ} (t0 : 0 ≤ t) : V t (p z) = phase (t * rest w E) • p (spun w z t) := by
  obtain ⟨C, hC⟩ := follows e z
  have a := (((V t).continuous.tendsto _).comp (hp z)).sub ((hp (spun w z t)).const_smul (phase (t * rest w E)))
  exact sub_eq_zero.mp (tendsto_nhds_unique a (squeeze_zero_norm (fun n => hC n t t0) (fading C t)))

end law

/-- The sign that a quantity gets in half a round, if it swings `m` times as fast as light goes round the universe. -/
noncomputable def half (m : ℤ) : ℝ := (-1) ^ m

theorem half_sq (m : ℤ) : half m * half m = 1 := by unfold half; rw [← mul_zpow]; norm_num

theorem half_phase (m : ℤ) : phase (Real.pi * m) = half m := by
  unfold phase half
  rw [show -Complex.I * ((Real.pi * (m : ℝ) : ℝ) : ℂ) = m * -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  push_cast; norm_num

/-- **The states of the closed universe.** A size below zero with the fields turned round is the same universe as the size above zero, seen from the opposite side. So a state may only change by the sign `ε` when all is replaced by its mirror image. -/
noncomputable def same (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (w : I → ℤ) (ε : ℂ) : Submodule ℂ J :=
  ((LinearMap.ker ((flip fun i => half_sq (w i)).toLinearMap - ε • LinearMap.id)).map j.toLinearMap).topologicalClosure

section universe_
variable [DecidableEq I] {w : I → ℤ} {E : ℝ} {V : ℝ → J →ₗᵢ[ℂ] J} {ε : ℂ}

/-- The states of the closed universe are those that are again what they were, up to a factor, after the time `π`. -/
theorem same_iff (dense : DenseRange j) (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V) (ε2 : ε * ε = 1) (x : J) : x ∈ same j w ε ↔ V Real.pi x = (phase (Real.pi * rest (fun i => (w i : ℝ)) E) * ε) • x := by
  have im := image e Real.pi_pos.le (fun i => half_sq (w i)) fun i => half_phase (w i)
  set c := phase (Real.pi * rest (fun i => (w i : ℝ)) E)
  have c0 : c ≠ 0 := fun h => by have := phase_norm (Real.pi * rest (fun i => (w i : ℝ)) E); rw [show phase _ = 0 from h, norm_zero] at this; exact zero_ne_one this
  constructor
  · intro hx
    have le : same j w ε ≤ LinearMap.ker ((V Real.pi).toLinearMap - (c * ε) • LinearMap.id) := Submodule.topologicalClosure_minimal _ (by
      rintro _ ⟨f, hf, rfl⟩
      have hf' : flip (fun i => half_sq (w i)) f = ε • f := sub_eq_zero.mp hf
      show V Real.pi (j f) - (c * ε) • j f = 0
      rw [im, hf', map_smul, smul_smul, sub_self]) (isClosed_singleton.preimage (((V Real.pi).continuous).sub (continuous_const_smul (c * ε))))
    exact sub_eq_zero.mp (le hx)
  · intro hx
    let T : J → J := fun y => (2⁻¹ : ℂ) • (y + (ε * c⁻¹) • V Real.pi y)
    have cT : Continuous T := (continuous_id.add ((V Real.pi).continuous.const_smul _)).const_smul _
    have fx : T x = x := by
      show (2⁻¹ : ℂ) • (x + (ε * c⁻¹) • V Real.pi x) = x
      rw [hx, smul_smul, show ε * c⁻¹ * (c * ε) = 1 by rw [show ε * c⁻¹ * (c * ε) = ε * ε * (c⁻¹ * c) by ring, ε2, inv_mul_cancel₀ c0, one_mul], one_smul, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← fx]
    refine map_mem_closure cT (dense x) ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨(2⁻¹ : ℂ) • (f + ε • flip (fun i => half_sq (w i)) f), ?_, ?_⟩
    · show flip _ ((2⁻¹ : ℂ) • (f + ε • flip _ f)) - ε • ((2⁻¹ : ℂ) • (f + ε • flip _ f)) = 0
      rw [map_smul, map_add, map_smul, flip_twice, smul_comm ε (2⁻¹ : ℂ), smul_add ε, smul_smul ε ε, ε2, one_smul, add_comm (ε • f), sub_self]
    · show j ((2⁻¹ : ℂ) • (f + ε • flip _ f)) = (2⁻¹ : ℂ) • (j f + (ε * c⁻¹) • V Real.pi (j f))
      rw [im, map_smul, map_add, map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem same_stays (dense : DenseRange j) (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V) (ε2 : ε * ε = 1) (t : ℝ) (x : J) (hx : x ∈ same j w ε) : V t x ∈ same j w ε := by
  rw [same_iff dense e ε2] at hx ⊢
  rw [← e.add, add_comm, e.add, hx, map_smul]

section middle
variable {i₀ : I} {p : (I → ℂ) → J} (hp : ∀ z, Tendsto (fun n => j (kept z n)) atTop (𝓝 (p z))) (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V)

omit [Fintype I] in
theorem spun_one (w : I → ℝ) (i₀ : I) (ζ : ℂ) (t : ℝ) : spun w (Pi.single i₀ ζ) t = Pi.single i₀ (ζ * phase (t * w i₀)) := funext fun i => by
  unfold spun
  by_cases h : i = i₀
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_mul]

include hp e in
theorem pair_goes (ζ : ℂ) {t : ℝ} (t0 : 0 ≤ t) : V t (pair i₀ p ε ζ) = phase (t * rest (fun i => (w i : ℝ)) E) • pair i₀ p ε (ζ * phase (t * w i₀)) := by
  unfold Lifetime.pair
  rw [map_add, map_smul, goes e hp _ t0, goes e hp _ t0, spun_one, spun_one, neg_mul, smul_add, smul_comm ε]

include hp e in
theorem pair_same (dense : DenseRange j) (ε2 : ε * ε = 1) (one : w i₀ = 1 ∨ w i₀ = -1) (ζ : ℂ) : pair i₀ p ε ζ ∈ same j w ε := by
  rw [same_iff dense e ε2, pair_goes hp e ζ Real.pi_pos.le, half_phase, show (half (w i₀) : ℂ) = -1 by rcases one with h | h <;> rw [h] <;> simp [half], mul_smul]
  congr 1
  unfold Lifetime.pair
  rw [smul_add, smul_smul, ε2, one_smul, mul_neg_one, neg_neg, add_comm]

omit [Fintype I] [DecidableEq I] in
/-- Within half a round no packet is again where it was, nor at the opposite place. -/
theorem parts (one : w i₀ = 1 ∨ w i₀ = -1) {t : ℝ} (t0 : 0 < t) (tπ : t < Real.pi) : phase (t * w i₀) ^ 2 ≠ 1 := fun h => by
  rw [pow_two, ← phase_add, ← phase_zero] at h
  obtain ⟨m, hm⟩ := phase_eq h
  have π0 := Real.pi_pos
  have q : |(m : ℝ)| * Real.pi = t := by
    rw [← abs_of_pos t0]
    nth_rw 1 [← abs_of_pos π0]
    rw [← abs_mul]
    rcases one with h | h <;> rw [h] at hm <;> push_cast at hm
    · congr 1; linarith
    · rw [← abs_neg]; congr 1; linarith
  have a : 0 < |(m : ℝ)| := by by_contra h; have := abs_nonneg (m : ℝ); have : |(m : ℝ)| = 0 := by linarith
                               rw [this, zero_mul] at q; linarith
  have b : |(m : ℝ)| < 1 := by by_contra h; push_neg at h; nlinarith
  have c : 0 < |m| := by exact_mod_cast a
  have d : |m| < 1 := by exact_mod_cast b
  omega

include hp e in
/-- **The universe is not again what it was before the time `π`.** -/
theorem not_yet (dense : DenseRange j) (ε2 : ε * ε = 1) (one : w i₀ = 1 ∨ w i₀ = -1) {t : ℝ} (t0 : 0 < t) (tπ : t < Real.pi) : ¬Whole (part V (same j w ε) (same_stays dense e ε2)) t := fun ⟨μ, h⟩ => by
  have a : V t (pair i₀ p ε 1) = μ • pair i₀ p ε 1 := congrArg Subtype.val (h ⟨_, pair_same hp e dense ε2 one 1⟩)
  rw [pair_goes hp e 1 t0.le, one_mul] at a
  have ne := parts one t0 tπ
  have := free' hp i₀ (ζ := ![1, phase (t * w i₀)]) (fun k l h => by
    fin_cases k <;> fin_cases l <;> simp at h ⊢
    · exact ne h.symm
    · exact ne (by rcases h with h | h <;> rw [h] <;> norm_num)) (fun k => by
    fin_cases k
    · exact one_ne_zero
    · exact fun h => by have := phase_norm (t * w i₀); rw [show phase _ = 0 from h, norm_zero] at this; exact zero_ne_one this) ε (c := ![-μ, phase (t * rest (fun i => (w i : ℝ)) E)]) (by
    rw [Fin.sum_univ_two]
    show -μ • pair i₀ p ε 1 + phase _ • pair i₀ p ε (phase _) = 0
    rw [a, neg_smul, neg_add_cancel]) 1
  have n := phase_norm (t * rest (fun i => (w i : ℝ)) E)
  rw [show phase _ = 0 from this, norm_zero] at n
  exact zero_ne_one n

include hp e in
/-- The universe has infinitely many independent states. -/
theorem vast (dense : DenseRange j) (ε2 : ε * ε = 1) (one : w i₀ = 1 ∨ w i₀ = -1) : ¬FiniteDimensional ℂ (same j w ε) := fun fd => by
  let v : Fin (Module.finrank ℂ (same j w ε) + 1) → same j w ε := fun k => ⟨pair i₀ p ε ((k : ℕ) + 1 : ℂ), pair_same hp e dense ε2 one _⟩
  have li : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c h k => by
    refine free' hp i₀ (ζ := fun k : Fin (Module.finrank ℂ (same j w ε) + 1) => ((k : ℕ) + 1 : ℂ)) (fun k l h => ?_) (fun k => Nat.cast_add_one_ne_zero (k : ℕ)) ε (c := c) ?_ k
    · have h' : (((k : ℕ) : ℂ) + 1) ^ 2 = (((l : ℕ) : ℂ) + 1) ^ 2 := h
      have : ((k : ℕ) + 1) ^ 2 = ((l : ℕ) + 1) ^ 2 := by exact_mod_cast h'
      exact Fin.ext (by have := Nat.pow_left_injective two_ne_zero this; omega)
    · have := congrArg Subtype.val h
      rwa [AddSubmonoidClass.coe_finset_sum] at this
  have := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

include hp e in
/-- It has two different energies that are not zero. -/
theorem levels (dense : DenseRange j) (ε2 : ε * ε = 1) (one : w i₀ = 1 ∨ w i₀ = -1) (full : Dense (Submodule.span ℂ {x | Sharp (part V (same j w ε) (same_stays dense e ε2)) x} : Set (same j w ε))) :
    ∃ (l l' : ℝ) (a b : same j w ε), Level (part V (same j w ε) (same_stays dense e ε2)) l a ∧ Level (part V (same j w ε) (same_stays dense e ε2)) l' b ∧ a ≠ 0 ∧ b ≠ 0 ∧ l ≠ 0 ∧ l' ≠ 0 ∧ l ≠ l' := by
  set V' := part V (same j w ε) (same_stays dense e ε2)
  by_contra no
  push_neg at no
  have m : Motion V' := Duration.part_motion ⟨e.none, e.add, e.cont⟩ _
  -- Then all states obey one quadratic law.
  obtain ⟨l, hl⟩ : ∃ l : ℝ, ∀ l' (b : same j w ε), Level V' l' b → b ≠ 0 → l' ≠ 0 → l' = l := by
    by_cases ex : ∃ (l : ℝ) (a : same j w ε), Level V' l a ∧ a ≠ 0 ∧ l ≠ 0
    · obtain ⟨l, a, ha, a0, l0⟩ := ex
      exact ⟨l, fun l' b hb b0 l0' => (no l l' a b ha hb a0 b0 l0 l0').symm⟩
    · push_neg at ex
      exact ⟨0, fun l' b hb b0 l0' => absurd (ex l' b hb b0) l0'⟩
  let t := Real.pi / 4
  have t0 : 0 < t := by have := Real.pi_pos; positivity
  let μ := phase (t * l)
  have quad : ∀ x : same j w ε, V' (t + t) x - (1 + μ) • V' t x + μ • x = 0 := fun x => by
    refine closure_minimal (s := (Submodule.span ℂ {x | Sharp V' x} : Set (same j w ε))) (t := {x | V' (t + t) x - (1 + μ) • V' t x + μ • x = 0}) (fun y hy => ?_) (isClosed_eq (((V' (t + t)).continuous.sub ((V' t).continuous.const_smul _)).add (continuous_const_smul _)) continuous_const) (full x)
    show V' (t + t) y - (1 + μ) • V' t y + μ • y = 0
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l', hy⟩ := h
      rcases eq_or_ne y 0 with rfl | y0
      · simp
      · rw [hy, hy]
        rcases eq_or_ne l' 0 with rfl | l0
        · rw [mul_zero, mul_zero, phase_zero, one_smul]; module
        · rw [hl l' y hy y0 l0, add_mul, phase_add]
          show (μ * μ) • y - (1 + μ) • μ • y + μ • y = 0
          module
    | zero => simp
    | add y y' _ _ a b =>
      rw [map_add, map_add]; linear_combination (norm := module) a + b
    | smul s y _ a =>
      rw [map_smul, map_smul]; linear_combination (norm := module) s • a
  have a : V (t + t) (pair i₀ p ε 1) - (1 + μ) • V t (pair i₀ p ε 1) + μ • pair i₀ p ε 1 = 0 := congrArg Subtype.val (quad ⟨_, pair_same hp e dense ε2 one 1⟩)
  rw [pair_goes hp e 1 t0.le, pair_goes hp e 1 (by positivity), one_mul, one_mul] at a
  have p1 := parts one t0 (show t < Real.pi by have := Real.pi_pos; show Real.pi / 4 < Real.pi; linarith)
  have p2 := parts one (show 0 < t + t by positivity) (show t + t < Real.pi by have := Real.pi_pos; show Real.pi / 4 + Real.pi / 4 < Real.pi; linarith)
  have n0 : ∀ a : ℝ, phase a ≠ 0 := fun a h => by have := phase_norm a; rw [h, norm_zero] at this; exact zero_ne_one this
  have p3 : phase (t * w i₀) ^ 2 ≠ phase ((t + t) * w i₀) ^ 2 := fun h => by
    rw [add_mul, phase_add] at h
    refine p1 (mul_left_cancel₀ (pow_ne_zero 2 (n0 (t * w i₀))) ?_)
    rw [mul_one, ← mul_pow, h]
  have := free' hp i₀ (ζ := ![1, phase (t * w i₀), phase ((t + t) * w i₀)]) (fun k l h => by
    fin_cases k <;> fin_cases l <;> simp at h ⊢
    · exact p1 h.symm
    · exact p2 h.symm
    · exact p1 (by rcases h with h | h <;> rw [h] <;> norm_num)
    · exact p3 h
    · exact p2 (by rcases h with h | h <;> rw [h] <;> norm_num)
    · exact p3 h.symm) (fun k => by
    fin_cases k
    · exact one_ne_zero
    · exact n0 _
    · exact n0 _) ε (c := ![μ, -((1 + μ) * phase (t * rest (fun i => (w i : ℝ)) E)), phase ((t + t) * rest (fun i => (w i : ℝ)) E)]) (by
    rw [Fin.sum_univ_three]
    show μ • pair i₀ p ε 1 + -((1 + μ) * phase _) • pair i₀ p ε (phase _) + phase _ • pair i₀ p ε (phase _) = 0
    rw [← a, smul_smul, neg_smul]; abel) 2
  exact n0 _ this

end middle

/-- **How long there is time in a closed universe.** In a closed universe the size and the fields that move like light swing round zero, when the time is that of clocks made of light. The size `x i₀` has the number `w i₀ = -1`, a field that swings `m` times as fast has the number `m`, and `E` is the energy of further light that is the same everywhere. A universe of size zero comes again after the time `π`: this is the whole of its life, from the beginning to the end (`span`).

    There is exactly one energy operator. After the time `π`, and not earlier, the whole universe is again what it was. In every state that never changes, almost every question with two or more "yes" states sees time, and its bare readings tell the time in every interval shorter than `π`. No question at all does so for an interval as long as `π`: no time whatsoever fits its readings. -/
theorem lifetime [CompleteSpace J] (dense : DenseRange j) (w : I → ℤ) (E : ℝ) {i₀ : I} (one : w i₀ = 1 ∨ w i₀ = -1) {ε : ℂ} (ε2 : ε * ε = 1) :
    (∃! V : ℝ → J →ₗᵢ[ℂ] J, Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V) ∧
    ∀ V : ℝ → J →ₗᵢ[ℂ] J, Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V → ∃ stays : ∀ t, ∀ x ∈ same j w ε, V t x ∈ same j w ε, ∃ m : Motion (part V (same j w ε) stays),
      let V' := part V (same j w ε) stays
      Whole V' Real.pi ∧ (∀ t, 0 < t → t < Real.pi → ¬Whole V' t) ∧
      (∀ ψ : Dom V' →ₗ[ℂ] ℂ, ψ ≠ 0 → (∀ t x, ψ (move V' m.add t x) = ψ x) → ∀ k : ℕ, Sure {c : Fin (k + 2) → Dom V' | Time V' (ins V') ψ c ∧ Reads V' (ins V') c Real.pi}) ∧
      ∀ (k : ℕ) (c : Fin k → Dom V') (R : Type) (t : R → ℝ) (a : ℝ), (∀ x, a ≤ x → x ≤ a + Real.pi → ∃ r, t r = x) → ∀ (κ : ℝ) (t' : R → ℝ), ¬Pace.Part (fun x y => ‖asked V' (ins V') c (t x) - asked V' (ins V') c (t y)‖) κ t' := by
  refine ⟨?_, fun V e => ?_⟩
  · obtain ⟨V, e⟩ := exists_energy dense (ruled (pull_cont (fun i => (w i : ℝ)) E) fun i => (w i : ℝ)) (ruled_at _) (ruled_swap _) (rule_mirror _ _)
    exact ⟨V, e, fun V' e' => funext fun t => LinearIsometry.ext fun x => only dense e' e t x⟩
  obtain ⟨p, hp⟩ := packets j
  have stays := same_stays dense e ε2
  have m : Motion (part V (same j w ε) stays) := Duration.part_motion ⟨e.none, e.add, e.cont⟩ stays
  haveI : CompleteSpace (same j w ε) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have whole : Whole (part V (same j w ε) stays) Real.pi := ⟨_, fun x => Subtype.ext ((same_iff dense e ε2 (x : J)).mp x.2)⟩
  have full := rounds m Real.pi_pos whole
  obtain ⟨l, l', a, b, ha, hb, a0, b0, l0, l0', ne⟩ := levels hp e dense ε2 one full
  exact ⟨stays, m, whole, fun t t0 tπ => not_yet hp e dense ε2 one t0 tπ, fun ψ ψ0 still k => HowLong.emerges m full (vast hp e dense ε2 one) ha hb a0 b0 l0 l0' ne Real.pi_pos (fun t t0 tπ => not_yet hp e dense ε2 one t0 tπ) ψ ψ0 still k,
    fun k c R t a fill κ t' => stops (world m.none m.add m.cont (ψ := 0) fun _ _ => rfl) Real.pi_pos whole c fill κ t'⟩

end universe_

/-- **If two quantities swing with speeds that do not fit together**, the universe is never again what it was. Then there is time for as long as one likes: take any state that never changes and any length `T`, and almost every question tells the time in every interval shorter than `T`. -/
theorem unequal [CompleteSpace J] [DecidableEq I] {w : I → ℝ} {E : ℝ} {i₀ i₁ : I} (odd : ∀ m n : ℤ, m ≠ 0 → m * w i₀ ≠ n * w i₁) (w1 : w i₁ ≠ 0) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (rule w (pull w E)) V) :
    (∀ x, 0 < x → ¬Whole V x) ∧ ∀ (m : Motion V) (ψ : Dom V →ₗ[ℂ] ℂ), ψ ≠ 0 → (∀ t x, ψ (move V m.add t x) = ψ x) → ∀ (k : ℕ) (T : ℝ), 0 < T → Sure {c : Fin (k + 2) → Dom V | Time V (ins V) ψ c ∧ Reads V (ins V) c T} := by
  obtain ⟨p, hp⟩ := packets j
  have turn : ∀ x, 0 < x → Whole V x → ∀ i, ∃ m : ℤ, x * w i = 2 * Real.pi * m := fun x x0 ⟨μ, hμ⟩ i => by
    have a := hμ (p (Pi.single i 1))
    rw [goes e hp _ x0.le, spun_one, one_mul] at a
    have q : phase (x * w i) = phase 0 := by
      by_contra ne
      rw [phase_zero] at ne
      have := free hp i (ζ := ![1, phase (x * w i)]) (fun k l h => by
        fin_cases k <;> fin_cases l <;> simp at h ⊢
        · exact ne h.symm
        · exact ne h) (c := ![-μ, phase (x * rest w E)]) (by
        rw [Fin.sum_univ_two]
        show -μ • p _ + phase _ • p _ = 0
        exact (congrArg (-μ • p (Pi.single i 1) + ·) a).trans (by rw [neg_smul, neg_add_cancel])) 1
      have n := phase_norm (x * rest w E)
      rw [show phase _ = 0 from this, norm_zero] at n
      exact zero_ne_one n
    obtain ⟨m, hm⟩ := phase_eq q
    exact ⟨m, by rw [← hm, sub_zero]⟩
  have never : ∀ x, 0 < x → ¬Whole V x := fun x x0 h => by
    obtain ⟨m, hm⟩ := turn x x0 h i₀
    obtain ⟨n, hn⟩ := turn x x0 h i₁
    have π0 := Real.pi_pos
    have n0 : n ≠ 0 := fun h => by rw [h, Int.cast_zero, mul_zero] at hn; exact (mul_ne_zero x0.ne' w1) hn
    refine odd n m n0 ?_
    have : x * (n * w i₀) = x * (m * w i₁) := by linear_combination (n : ℝ) * hm - (m : ℝ) * hn
    exact mul_left_cancel₀ x0.ne' this
  have big : ¬FiniteDimensional ℂ J := fun fd => by
    let v : Fin (Module.finrank ℂ J + 1) → J := fun k => p (Pi.single i₀ ((k : ℕ) : ℂ))
    have li : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c h k => free hp i₀ (ζ := fun k : Fin (Module.finrank ℂ J + 1) => ((k : ℕ) : ℂ)) (fun k l h => Fin.ext (Nat.cast_injective h)) h k
    have := li.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  exact ⟨never, fun m ψ ψ0 still k T T0 => Duration.emerges m big never ψ ψ0 still k T0⟩

/-- **The life of the closed universe in the theory of Einstein.** Its size begins at zero with the speed `b 0`, and is drawn back in proportion to itself. It is above zero up to the time `π`, and zero again at `π`. -/
theorem span {a b : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (b t) t) (hb : ∀ t, HasDerivAt b (-a t) t) (a0 : a 0 = 0) (b0 : 0 < b 0) : (∀ t, 0 < t → t < Real.pi → 0 < a t) ∧ a Real.pi = 0 := by
  have q : ∀ t, HasDerivAt (fun t => (a t - b 0 * Real.sin t) ^ 2 + (b t - b 0 * Real.cos t) ^ 2) 0 t := fun t => by
    have := (((ha t).sub ((Real.hasDerivAt_sin t).const_mul (b 0))).pow 2).add (((hb t).sub ((Real.hasDerivAt_cos t).const_mul (b 0))).pow 2)
    exact this.congr_deriv (by simp only [Pi.sub_apply]; push_cast; ring)
  have e : ∀ t, a t = b 0 * Real.sin t := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (q t).differentiableAt) (fun t => (q t).deriv) t 0
    simp [a0] at this
    nlinarith [sq_nonneg (a t - b 0 * Real.sin t), sq_nonneg (b t - b 0 * Real.cos t)]
  exact ⟨fun t t0 tπ => by rw [e]; exact mul_pos b0 (Real.sin_pos_of_pos_of_lt_pi t0 tπ), by rw [e, Real.sin_pi, mul_zero]⟩

/-- **Such a universe has a state that never changes**, if the energies of the size and of the fields add up to zero when nothing swings. This is so for the size and one field alone. -/
theorem still [CompleteSpace J] [DecidableEq I] (dense : DenseRange j) {w : I → ℤ} {E : ℝ} (zero : rest (fun i => (w i : ℝ)) E = 0) (i₀ : I) {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V)
    (stays : ∀ t, ∀ x ∈ same j w 1, V t x ∈ same j w 1) (m : Motion (part V (same j w 1) stays)) : ∃ ψ : Dom (part V (same j w 1) stays) →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move (part V (same j w 1) stays) m.add t x) = ψ x := by
  obtain ⟨p, hp⟩ := packets j
  have sp : ∀ t, spun (fun i => (w i : ℝ)) (0 : I → ℂ) t = 0 := fun t => funext fun i => zero_mul _
  have go : ∀ t, 0 ≤ t → V t (p 0) = p 0 := fun t t0 => by rw [goes e hp 0 t0, zero, mul_zero, phase_zero, one_smul, sp]
  have fix : ∀ t, V t (p 0) = p 0 := fun t => by
    rcases le_total 0 t with h | h
    · exact go t h
    · have := e.add t (-t) (p 0)
      rwa [add_neg_cancel, e.none, go _ (by linarith), eq_comm] at this
  have p0 : p 0 ≠ 0 := fun h => by
    have := free hp i₀ (κ := Unit) (ζ := fun _ => 0) (fun _ _ _ => rfl) (c := fun _ => 1) (by simp [h]) ()
    exact one_ne_zero this
  have ps : p 0 ∈ same j w 1 := by rw [same_iff dense e (one_mul 1), fix, zero, mul_zero, phase_zero, one_mul, one_smul]
  let P : Dom (part V (same j w 1) stays) := ⟨⟨p 0, ps⟩, by
    obtain ⟨h, -⟩ := level_gen (V := part V (same j w 1) stays) (l := 0) (a := ⟨p 0, ps⟩) fun t => Subtype.ext (by rw [mul_zero, phase_zero, one_smul]; exact fix t)
    exact h⟩
  refine ⟨(innerₛₗ ℂ P), fun h => p0 ?_, fun t x => ?_⟩
  · have := LinearMap.congr_fun h P
    have : (⟪p 0, p 0⟫_ℂ) = 0 := this
    exact inner_self_eq_zero.mp this
  · show ⟪p 0, V t (x : same j w 1)⟫_ℂ = ⟪p 0, ((x : same j w 1) : J)⟫_ℂ
    conv_lhs => rw [← fix t]
    exact (V t).inner_map_map _ _

#print axioms image
#print axioms only
#print axioms same_iff
#print axioms lifetime
#print axioms unequal
#print axioms span
#print axioms still
end Lifetime
