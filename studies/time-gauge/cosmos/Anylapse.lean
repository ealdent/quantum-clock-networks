import Anytime
import Strongweak

/- **The choice of the lapse, and a time that runs differently at different places.**

Relativity has no time of its own. It has one equation without time for each place `x`, and a free function, the lapse `N x`, says how fast one goes ahead at each place. `Anytime.any_time` is about one equation. Here it is used for all of them.

**What is proved.**
1. A state that obeys an equation without time obeys it also after it is multiplied with any lapse (`times_obeys`). A state that obeys the equation at every place obeys the one equation that belongs to any choice of the lapses (`every_lapse`), and the other way around (`lapse_all`).
2. Such a state contains Schrödinger's equation along every history, for every choice of the lapses. The energy at each place counts with the lapse there (`many_times`). If the energies at the places are fixed and commute, the content at the place `x` gets older by the integral of the lapse at `x` (`ages`).
3. Hamilton's function does not change along a history (`ham_kept`). Where it is zero, another lapse gives the same history at another pace (`other_lapse`), and what the state says after the same piece of the history is the same up to the errors (`same_age`).

**What this does not show.** The number of places is finite, the number of heavy variables is finite, and the energy of the content is a bounded operator. It is not shown that there is a state that obeys the equations at all places. This depends on whether the equations agree with each other, and nothing about that is assumed or proved. The history and the packet are given. `same_age` changes the lapse of one equation. It does not compare two choices with different ratios of the lapses at the places, because these have different histories. The errors are absolute, as in `any_time`: they say something only if the answer is not much smaller than its neighbours. -/
namespace Anylapse
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Part A. One equation and a lapse -/

/-- The second slope of a function, first in the direction `i` and then in the direction `j`. -/
noncomputable def twice (N : (ι → ℝ) → ℝ) (q : ι → ℝ) (i j : ι) : ℝ := fderiv ℝ (fun q => hill N q i) q (along j)

/-- **The equation multiplied with a lapse** `N`, a function of the heavy variables. The metric, the shift, the potential and the energy are multiplied with `N`. The slopes of `N` come in because in the weak form the slopes stand at the wave one looks with. -/
noncomputable def times (L : Law ι W) (N : (ι → ℝ) → ℝ) : Law ι W where
  metric q i j := N q * L.metric q i j
  shift q i := N q * L.shift q i
  V q := N q * L.V q
  first q i := N q * L.first q i + 2 * ∑ j, L.metric q i j * hill N q j
  fade q := N q * L.fade q + ∑ i, L.shift q i * hill N q i
  tail q := N q * L.tail q + ∑ i, L.first q i * hill N q i + ∑ i, ∑ j, L.metric q i j * twice N q i j
  energy q := N q • L.energy q

/-- The slope of a smooth function is smooth. -/
theorem hill_smooth {N : (ι → ℝ) → ℝ} {m : ℕ} (sN : ContDiff ℝ (m + 1 : ℕ) N) (i : ι) : ContDiff ℝ m fun q => hill N q i :=
  (sN.fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- The second slope of a smooth function is smooth. -/
theorem twice_smooth {N : (ι → ℝ) → ℝ} {m : ℕ} (sN : ContDiff ℝ (m + 2 : ℕ) N) (i j : ι) : ContDiff ℝ m fun q => twice N q i j :=
  hill_smooth (hill_smooth (m := m + 1) sN i) j

/-- The equation multiplied with a smooth lapse has smooth coefficients. -/
theorem times_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) {N : (ι → ℝ) → ℝ} (sN : ContDiff ℝ (n + 3 : ℕ) N) : (times L N).Smooth n where
  metric i j := sN.mul (o.metric i j)
  shift i := sN.mul (o.shift i)
  V := sN.mul o.V
  first i := ((sN.of_le (by norm_cast; omega)).mul (o.first i)).add (contDiff_const.mul (ContDiff.sum fun j _ => ((o.metric i j).of_le (by norm_cast; omega)).mul ((hill_smooth (m := n + 2) sN j).of_le (by norm_cast; omega))))
  fade := ((sN.of_le (by norm_cast; omega)).mul o.fade).add (ContDiff.sum fun i _ => ((o.shift i).of_le (by norm_cast; omega)).mul ((hill_smooth (m := n + 2) sN i).of_le (by norm_cast; omega)))
  tail := (((sN.of_le (by norm_cast; omega)).mul o.tail).add (ContDiff.sum fun i _ => (o.first i).mul ((hill_smooth (m := n + 2) sN i).of_le (by norm_cast; omega)))).add
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((o.metric i j).of_le (by norm_cast; omega)).mul (twice_smooth (m := n + 1) sN i j))
  energy := (sN.of_le (by norm_cast; omega)).smul o.energy
  even q i j := by simp only [times, o.even q i j]

/-- **The product rule.** To look with `f` at the equation multiplied with `N` is the same as to look with `f N` at the equation itself. -/
theorem turn_times (L : Law ι W) (even : ∀ q i j, L.metric q i j = L.metric q j i) (N : (ι → ℝ) → ℝ) (K : ℝ) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) (q : ι → ℝ) :
    turn (times L N) K f f₁ f₂ q = turn L K (fun q => f q * N q) (fun i q => f₁ i q * N q + f q * hill N q i)
      (fun i j q => (f₂ i j q * N q + f₁ i q * hill N q j) + (f₁ j q * hill N q i + f q * twice N q i j)) q := by
  have a : ∑ i, ∑ j, (L.metric q i j : ℂ) * ((f₂ i j q * N q + f₁ i q * hill N q j) + (f₁ j q * hill N q i + f q * twice N q i j))
      = ∑ i, ∑ j, ((N q * L.metric q i j : ℝ) : ℂ) * f₂ i j q + ∑ i, 2 * (∑ j, (L.metric q i j : ℂ) * hill N q j) * f₁ i q + (∑ i, ∑ j, (L.metric q i j : ℂ) * twice N q i j) * f q := by
    have s : ∑ i, ∑ j, (L.metric q i j : ℂ) * (f₁ j q * hill N q i) = ∑ i, (∑ j, (L.metric q i j : ℂ) * hill N q j) * f₁ i q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [even q j i]; ring
    have s' : ∑ i, 2 * (∑ j, (L.metric q i j : ℂ) * hill N q j) * f₁ i q = ∑ i, (∑ j, (L.metric q i j : ℂ) * hill N q j) * f₁ i q + ∑ i, ∑ j, (L.metric q i j : ℂ) * (f₁ j q * hill N q i) := by
      rw [s, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [s']
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  have b : ∑ i, (L.first q i : ℂ) * (f₁ i q * N q + f q * hill N q i) = ∑ i, (N q * L.first q i : ℂ) * f₁ i q + (∑ i, (L.first q i : ℂ) * hill N q i) * f q := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have d : ∑ i, (L.shift q i : ℂ) * (f₁ i q * N q + f q * hill N q i) = ∑ i, ((N q * L.shift q i : ℝ) : ℂ) * f₁ i q + (∑ i, (L.shift q i : ℂ) * hill N q i) * f q := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have e : ∑ i, ((N q * L.first q i + 2 * ∑ j, L.metric q i j * hill N q j : ℝ) : ℂ) * f₁ i q = ∑ i, (N q * L.first q i : ℂ) * f₁ i q + ∑ i, 2 * (∑ j, (L.metric q i j : ℂ) * hill N q j) * f₁ i q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [turn, times]
  rw [a, b, d, e]
  push_cast
  ring

/-- If one can look with `f`, one can look with `f N`. -/
theorem test_times {k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) {N : (ι → ℝ) → ℝ} (sN : ContDiff ℝ 2 N) :
    Test k (fun q => f q * N q) (fun i q => f₁ i q * N q + f q * hill N q i) (fun i j q => (f₂ i j q * N q + f₁ i q * hill N q j) + (f₁ j q * hill N q i + f q * twice N q i j)) := by
  have cN : Continuous fun q => (N q : ℂ) := Complex.continuous_ofReal.comp sN.continuous
  have h₁ : ∀ i, ContDiff ℝ (1 : ℕ) fun q => hill N q i := fun i => hill_smooth (m := 1) sN i
  have c₁ : ∀ i, Continuous fun q => (hill N q i : ℂ) := fun i => Complex.continuous_ofReal.comp (h₁ i).continuous
  have c₂ : ∀ i j, Continuous fun q => (twice N q i j : ℂ) := fun i j => Complex.continuous_ofReal.comp (twice_smooth (m := 0) sN i j).continuous
  have d : ∀ i, Strongweak.SlopeOn univ (along i) (fun q => (N q : ℂ)) fun q => (hill N q i : ℂ) := fun i => Strongweak.slope_real isOpen_univ (sN.of_le (by norm_num)).contDiffOn i
  have d₁ : ∀ i j, Strongweak.SlopeOn univ (along j) (fun q => (hill N q i : ℂ)) fun q => (twice N q i j : ℂ) := fun i j => Strongweak.slope_real isOpen_univ (h₁ i).contDiffOn j
  have mul := fun {e : ι → ℝ} {f f' c c' : (ι → ℝ) → ℂ} (a : Slope e f f') (b : Strongweak.SlopeOn univ e c c') (q : ι → ℝ) => Strongweak.slope_mul (fun q _ => a q) b q (mem_univ q)
  exact {
    cont := t.cont.mul cN
    cont₁ := fun i => ((t.cont₁ i).mul cN).add (t.cont.mul (c₁ i))
    cont₂ := fun i j => (((t.cont₂ i j).mul cN).add ((t.cont₁ i).mul (c₁ j))).add (((t.cont₁ j).mul (c₁ i)).add (t.cont.mul (c₂ i j)))
    zero := fun q hq => by simp [t.zero q hq]
    zero₁ := fun i q hq => by simp [t.zero q hq, t.zero₁ i q hq]
    zero₂ := fun i j q hq => by simp [t.zero q hq, t.zero₁ _ q hq, t.zero₂ i j q hq]
    slope := fun i => mul (t.slope i) (d i)
    slope₁ := fun i j q => (mul (t.slope₁ i j) (d j) q).add (mul (t.slope j) (d₁ i j) q) }

/-- **A state that obeys the equation obeys it also after it is multiplied with any lapse.** The lapse needs two continuous slopes. It may be zero or negative somewhere. -/
theorem times_obeys {L : Law ι W} (even : ∀ q i j, L.metric q i j = L.metric q j i) {N : (ι → ℝ) → ℝ} (sN : ContDiff ℝ 2 N) {K : ℝ} {k : Set (ι → ℝ)} {Ψ : (ι → ℝ) → W} (so : Obeys L K k Ψ) : Obeys (times L N) K k Ψ := by
  intro f f₁ f₂ t
  have := so _ _ _ (test_times t sN)
  simp only [turn_times L even N K f f₁ f₂]
  rw [this]
  congr 1
  refine integral_congr_ae (.of_forall fun q => ?_)
  show (f q * N q) • L.energy q (Ψ q) = f q • (N q • L.energy q) (Ψ q)
  rw [ContinuousLinearMap.smul_apply, mul_smul, Complex.coe_smul]

/-! ### Part B. The equations at all places -/

section places
variable {X : Type*} [Fintype X]

/-- **The sum of finitely many equations**, one for each place `x`. -/
noncomputable def total (C : X → Law ι W) : Law ι W where
  metric q i j := ∑ x, (C x).metric q i j
  shift q i := ∑ x, (C x).shift q i
  V q := ∑ x, (C x).V q
  first q i := ∑ x, (C x).first q i
  fade q := ∑ x, (C x).fade q
  tail q := ∑ x, (C x).tail q
  energy q := ∑ x, (C x).energy q

omit [DecidableEq ι] in
/-- The sum of equations with smooth coefficients has smooth coefficients. -/
theorem total_smooth {C : X → Law ι W} {n : ℕ} (o : ∀ x, (C x).Smooth n) : (total C).Smooth n where
  metric i j := ContDiff.sum fun x _ => (o x).metric i j
  shift i := ContDiff.sum fun x _ => (o x).shift i
  V := ContDiff.sum fun x _ => (o x).V
  first i := ContDiff.sum fun x _ => (o x).first i
  fade := ContDiff.sum fun x _ => (o x).fade
  tail := ContDiff.sum fun x _ => (o x).tail
  energy := ContDiff.sum fun x _ => (o x).energy
  even q i j := Finset.sum_congr rfl fun x _ => (o x).even q i j

omit [DecidableEq ι] in
/-- The sum turned around is the sum of the equations turned around. -/
theorem turn_total (C : X → Law ι W) (K : ℝ) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) (q : ι → ℝ) :
    turn (total C) K f f₁ f₂ q = ∑ x, turn (C x) K f f₁ f₂ q := by
  have a : ∑ i, ∑ j, ((∑ x, (C x).metric q i j : ℝ) : ℂ) * f₂ i j q = ∑ x, ∑ i, ∑ j, ((C x).metric q i j : ℂ) * f₂ i j q := by
    rw [Finset.sum_comm]
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ (α := X))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have b : ∀ g : X → ι → ℝ, ∑ i, ((∑ x, g x i : ℝ) : ℂ) * f₁ i q = ∑ x, ∑ i, (g x i : ℂ) * f₁ i q := fun g => by
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [turn, total]
  rw [a, b fun x => (C x).first q, b fun x => (C x).shift q]
  simp only [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- A continuous state that obeys each of the equations in a compact set obeys their sum there. -/
theorem total_obeys {C : X → Law ι W} {n : ℕ} (o : ∀ x, (C x).Smooth n) {K : ℝ} {k : Set (ι → ℝ)} (kc : IsCompact k) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (so : ∀ x, Obeys (C x) K k Ψ) : Obeys (total C) K k Ψ := by
  intro f f₁ f₂ t
  have i₁ : ∀ x, Integrable fun q => turn (C x) K f f₁ f₂ q • Ψ q := fun x =>
    ((Anytime.turn_cont (o x) K t).smul cΨ).integrable_of_hasCompactSupport (.intro kc fun q hq => by simp [Anytime.turn_out (C x) K t hq])
  have i₂ : ∀ x, Integrable fun q => f q • (C x).energy q (Ψ q) := fun x =>
    (t.cont.smul ((o x).energy.continuous.clm_apply cΨ)).integrable_of_hasCompactSupport (.intro kc fun q hq => by simp [t.zero q hq])
  have l : ∀ q, turn (total C) K f f₁ f₂ q • Ψ q = ∑ x, turn (C x) K f f₁ f₂ q • Ψ q := fun q => by rw [turn_total, Finset.sum_smul]
  have r : ∀ q, f q • (total C).energy q (Ψ q) = ∑ x, f q • (C x).energy q (Ψ q) := fun q => by simp only [total, ContinuousLinearMap.sum_apply, Finset.smul_sum]
  simp only [l, r]
  rw [integral_finset_sum _ fun x _ => i₁ x, integral_finset_sum _ fun x _ => i₂ x, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => so x f f₁ f₂ t

/-- **A state that obeys the equation at every place obeys the one equation that belongs to any choice of the lapse.** `N x` is the lapse at the place `x`, any smooth function of the heavy variables. -/
theorem every_lapse {C : X → Law ι W} {n : ℕ} (o : ∀ x, (C x).Smooth n) {K : ℝ} {k : Set (ι → ℝ)} (kc : IsCompact k) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (so : ∀ x, Obeys (C x) K k Ψ)
    {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiff ℝ (n + 3 : ℕ) (N x)) : Obeys (total fun x => times (C x) (N x)) K k Ψ :=
  total_obeys (fun x => times_smooth (o x) (sN x)) kc cΨ fun x => times_obeys (o x).even ((sN x).of_le (by norm_cast; omega)) (so x)

/-- **The equations at all places say the same as the one equation with every choice of the lapse.** -/
theorem lapse_all [DecidableEq X] {C : X → Law ι W} {n : ℕ} (o : ∀ x, (C x).Smooth n) {K : ℝ} {k : Set (ι → ℝ)} (kc : IsCompact k) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) :
    (∀ x, Obeys (C x) K k Ψ) ↔ ∀ N : X → (ι → ℝ) → ℝ, (∀ x, ContDiff ℝ (n + 3 : ℕ) (N x)) → Obeys (total fun x => times (C x) (N x)) K k Ψ := by
  refine ⟨fun so N sN => every_lapse o kc cΨ so sN, fun so x f f₁ f₂ t => ?_⟩
  have := so (fun y _ => if y = x then 1 else 0) (fun y => contDiff_const) f f₁ f₂ t
  have h : ∀ (r : ℝ) q i, hill (fun _ : ι → ℝ => r) q i = 0 := fun r q i => by simp [hill]
  have h₂ : ∀ (r : ℝ) q i j, twice (fun _ : ι → ℝ => r) q i j = 0 := fun r q i j => by simp [twice, h]
  have l : ∀ q, turn (total fun y => times (C y) fun _ => if y = x then 1 else 0) K f f₁ f₂ q = turn (C x) K f f₁ f₂ q := fun q => by
    rw [turn_total, Finset.sum_eq_single x]
    · simp [turn, times, h, h₂]
    · intro y _ ne
      simp [turn, times, h, h₂, ne]
    · simp
  have r : ∀ q, (total fun y => times (C y) fun _ => if y = x then 1 else 0).energy q = (C x).energy q := fun q => by
    show ∑ y, (if y = x then (1 : ℝ) else 0) • (C y).energy q = _
    simp
  simpa only [l, r] using this
end places
/-! ### Part C. Histories with a lapse -/

/-- Hamilton's function is multiplied with the lapse. -/
theorem ham_times (L : Law ι W) (N : (ι → ℝ) → ℝ) (p q : ι → ℝ) : ham (times L N) p q = N q * ham L p q := by
  simp only [ham, times, mul_add, Finset.mul_sum]
  congr 2
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The speed is multiplied with the lapse. -/
theorem speed_times (L : Law ι W) (N : (ι → ℝ) → ℝ) (p q : ι → ℝ) (i : ι) : speed (times L N) p q i = N q * speed L p q i := by
  simp only [speed, times, mul_add, Finset.mul_sum, mul_assoc]

/-- The slope of Hamilton's function, with a lapse. The last part has the slope of the lapse, and it is zero where Hamilton's function is zero. -/
theorem hill_times {L : Law ι W} {n : ℕ} (o : L.Smooth n) {N : (ι → ℝ) → ℝ} (sN : Differentiable ℝ N) (p q : ι → ℝ) (i : ι) :
    hill (ham (times L N) p) q i = N q * hill (ham L p) q i + ham L p q * hill N q i := by
  have e : ham (times L N) p = fun q => N q * ham L p q := funext fun q => ham_times L N p q
  have d := ((sN q).hasFDerivAt.mul (((ham_smooth o p).differentiable (by norm_cast; omega)) q).hasFDerivAt).fderiv
  rw [hill, e]
  exact congrArg (fun l : (ι → ℝ) →L[ℝ] ℝ => l (along i)) d

omit [DecidableEq ι] in
/-- A path whose components have slopes has a slope. -/
theorem path {q : ℝ → ι → ℝ} {q' : ι → ℝ} {s : ℝ} (d : ∀ i, HasDerivAt (fun s => q s i) (q' i) s) : HasDerivAt q q' s :=
  hasFDerivAt_pi'.mpr fun i => (d i).hasFDerivAt.congr_fderiv (by ext; simp)

/-- The slope of Hamilton's function along any path of the heavy variables and their momenta. -/
theorem ham_path {L : Law ι W} {n : ℕ} (o : L.Smooth n) {q p : ℝ → ι → ℝ} {q' p' : ι → ℝ} {s : ℝ} (dq : ∀ i, HasDerivAt (fun s => q s i) (q' i) s) (dp : ∀ i, HasDerivAt (fun s => p s i) (p' i) s) :
    HasDerivAt (fun s => ham L (p s) (q s)) (∑ i, hill (ham L (p s)) (q s) i * q' i + 2 * ∑ i, speed L (p s) (q s) i * p' i) s := by
  have chain : ∀ {c : (ι → ℝ) → ℝ}, ContDiff ℝ (n + 3 : ℕ) c → HasDerivAt (fun s => c (q s)) (fderiv ℝ c (q s) q') s := fun sc =>
    (sc.differentiable (by norm_cast; omega) (q s)).hasFDerivAt.comp_hasDerivAt s (path dq)
  have any : ∀ {r : ℝ → ι → ℝ} {r' : ι → ℝ}, (∀ i, HasDerivAt (fun s => r s i) (r' i) s) → HasDerivAt (fun s => ham L (r s) (q s))
      (∑ i, ∑ j, ((fderiv ℝ (fun q => L.metric q i j) (q s) q' * r s i + L.metric (q s) i j * r' i) * r s j + L.metric (q s) i j * r s i * r' j)
        + 2 * ∑ i, (fderiv ℝ (fun q => L.shift q i) (q s) q' * r s i + L.shift (q s) i * r' i) + fderiv ℝ L.V (q s) q') s := fun dr => by
    unfold ham
    exact ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ((chain (o.metric i j)).mul (dr i)).mul (dr j)).add ((HasDerivAt.fun_sum fun i _ => (chain (o.shift i)).mul (dr i)).const_mul 2)).add (chain o.V)
  have still := (any (r := fun _ => p s) (r' := 0) fun i => hasDerivAt_const s (p s i)).unique (chain (ham_smooth o (p s)))
  simp only [Pi.zero_apply, mul_zero, add_zero] at still
  refine (any dp).congr_deriv ?_
  rw [← hill_sum, ← still]
  have a : ∑ i, ∑ j, L.metric (q s) i j * p s i * p' j = ∑ i, (∑ j, L.metric (q s) i j * p s j) * p' i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [o.even (q s) j i]
  have b : ∑ i, ∑ j, L.metric (q s) i j * p' i * p s j = ∑ i, (∑ j, L.metric (q s) i j * p s j) * p' i := Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [speed, add_mul, Finset.sum_add_distrib]
  rw [a, b]
  ring

/-- **Hamilton's function does not change along a history.** So it stays zero if it is zero at the start. -/
theorem ham_kept {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) : ∀ s ∈ Icc 0 T, ham L (p s) (q₀ s) = ham L (p 0) (q₀ 0) := by
  have d : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => ham L (p s) (q₀ s)) 0 s := fun s hs => (ham_path o (y.goes s hs) (y.pushed s hs)).congr_deriv (by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring)
  exact constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt) fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt

/-- **Another lapse gives the same history at another pace.** Let Hamilton's function be zero along a history. If `σ` goes ahead with the speed `N`, then the history taken at `σ s` is a history of the equation multiplied with `N`. This needs that Hamilton's function is zero: the force of the new equation is `N` times the old force and a part `- ham · ∂N / 2`. The second part pushes the heavy variables off the old history if `ham` is not zero and the lapse depends on the heavy variables. -/
theorem other_lapse {L : Law ι W} {n : ℕ} (o : L.Smooth n) {N : (ι → ℝ) → ℝ} (sN : Differentiable ℝ N) {T T' : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) (zero : ∀ s ∈ Icc 0 T, ham L (p s) (q₀ s) = 0)
    {σ : ℝ → ℝ} (dσ : ∀ s ∈ Icc 0 T', HasDerivAt σ (N (q₀ (σ s))) s) (inside : ∀ s ∈ Icc 0 T', σ s ∈ Icc 0 T) : Motion (times L N) T' (q₀ ∘ σ) (p ∘ σ) where
  goes s hs i := ((y.goes (σ s) (inside s hs) i).comp s (dσ s hs)).congr_deriv (by rw [comp_apply, comp_apply, speed_times, mul_comm])
  pushed s hs i := ((y.pushed (σ s) (inside s hs) i).comp s (dσ s hs)).congr_deriv (by
    rw [comp_apply, comp_apply, hill_times o sN, zero _ (inside s hs)]
    ring)

/-- **Schrödinger's equation at the other pace.** If `φ` obeys it with the energy of the content on the history, then `φ` taken at `σ s` obeys it with the energy multiplied with the lapse. At the two ends the slopes are taken from inside. -/
theorem other_time {L : Law ι W} {N : (ι → ℝ) → ℝ} {T T' : ℝ} {q₀ : ℝ → ι → ℝ} {σ : ℝ → ℝ} (dσ : ∀ s ∈ Icc 0 T', HasDerivAt σ (N (q₀ (σ s))) s) (inside : ∀ s ∈ Icc 0 T', σ s ∈ Icc 0 T)
    {φ : ℝ → W} (dφ : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ (-(Complex.I • L.energy (q₀ s) (φ s))) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T', HasDerivWithinAt (φ ∘ σ) (-(Complex.I • (times L N).energy ((q₀ ∘ σ) s) ((φ ∘ σ) s))) (Icc 0 T') s := fun s hs => by
  refine ((dφ (σ s) (inside s hs)).scomp s (dσ s hs).hasDerivWithinAt inside).congr_deriv ?_
  show N (q₀ (σ s)) • -(Complex.I • L.energy (q₀ (σ s)) (φ (σ s))) = -(Complex.I • (N (q₀ (σ s)) • L.energy (q₀ (σ s))) (φ (σ s)))
  rw [ContinuousLinearMap.smul_apply, smul_neg, smul_comm]

/-! ### Part D. One history with two lapses -/

/-- A state that obeys the equation in a set obeys it in each part of the set. -/
theorem obeys_part {L : Law ι W} {K : ℝ} {k k' : Set (ι → ℝ)} (sub : k' ⊆ k) {Ψ : (ι → ℝ) → W} (so : Obeys L K k Ψ) : Obeys L K k' Ψ := fun f f₁ f₂ t =>
  so f f₁ f₂ { t with
    zero := fun q hq => t.zero q fun h => hq (sub h)
    zero₁ := fun i q hq => t.zero₁ i q fun h => hq (sub h)
    zero₂ := fun i j q hq => t.zero₂ i j q fun h => hq (sub h) }

omit [DecidableEq ι] in
/-- The neighbourhood of a history at another pace is a part of the old neighbourhood. -/
theorem tube_part {T T' R : ℝ} {q₀ : ℝ → ι → ℝ} {σ : ℝ → ℝ} (inside : ∀ s ∈ Icc 0 T', σ s ∈ Icc 0 T) : tube T' R (q₀ ∘ σ) ⊆ tube T R q₀ := by
  rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
  exact ⟨(σ s, x), ⟨inside s hs, hx⟩, rfl⟩

omit [DecidableEq ι] in
/-- A real multiple of a self-adjoint energy is self-adjoint. -/
theorem real_self {H : W →L[ℂ] W} (self : ∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) (r : ℝ) (x y : W) : ⟪(r • H) x, y⟫_ℂ = ⟪x, (r • H) y⟫_ℂ := by
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, self, Complex.conj_ofReal]

omit [DecidableEq ι] in
/-- Schrödinger's equation with a continuous bounded energy has a solution for every start. -/
theorem evolves [CompleteSpace W] {T : ℝ} (T0 : 0 ≤ T) {H : ℝ → W →L[ℂ] W} (cH : ContinuousOn H (Icc 0 T)) (u : W) : ∃ φ : ℝ → W, φ 0 = u ∧ Continuous φ ∧ ∀ s ∈ Icc 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s := by
  have cG : Continuous fun s => H (projIcc 0 T T0 s) := (continuousOn_iff_continuous_restrict.mp cH).comp continuous_projIcc
  let R : ℝ → W →L[ℝ] W := fun s => (-(Complex.I • H (projIcc 0 T T0 s))).restrictScalars ℝ
  obtain ⟨φ, φ0, dφ⟩ := Solve.exists_start (A := R) (fun v => by
    show Continuous fun s => -(Complex.I • H (projIcc 0 T T0 s) v)
    exact ((cG.clm_apply continuous_const).const_smul _).neg) u
  refine ⟨φ, φ0, continuous_iff_continuousAt.mpr fun s => (dφ s).continuousAt, fun s hs => (dφ s).congr_deriv ?_⟩
  show -(Complex.I • H (projIcc 0 T T0 s) (φ s)) = _
  rw [projIcc_of_mem T0 hs]

/-- **The choice of the lapse makes no difference for what the state says.** One state, one history with Hamilton's function zero, and two packets with the same start: one goes along the history with the lapse one, the other with the lapse `N`. After the same piece of the history, the two answers of the state are the same, up to the errors of `any_time` for both. The content has the same age, whatever the lapse. The widths of the two packets may differ after the start. -/
theorem same_age [CompleteSpace W] (n : ℕ) {L : Law ι W} (o : L.Smooth n) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) {N : (ι → ℝ) → ℝ} (sN : ContDiff ℝ (n + 3 : ℕ) N)
    {T T' R : ℝ} (T0 : 0 ≤ T) (T0' : 0 ≤ T') (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) (zero : ham L (p 0) (q₀ 0) = 0)
    {σ : ℝ → ℝ} (σ0 : σ 0 = 0) (dσ : ∀ s ∈ Icc 0 T', HasDerivAt σ (N (q₀ (σ s))) s) (inside : ∀ s ∈ Icc 0 T', σ s ∈ Icc 0 T)
    {M M' : ℝ → ι → ι → ℂ} {c c' : ℝ → ℂ} {A A' : ℝ → ℝ} (g : Goes L T q₀ p M c A) (g' : Goes (times L N) T' (q₀ ∘ σ) (p ∘ σ) M' c' A') (M0 : M' 0 = M 0) (c0 : c' 0 = c 0) (A0 : A' 0 = A 0) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → (∀ s ∈ Icc 0 T', ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R (q₀ ∘ σ) (p ∘ σ) M' c' A' Ψ s l‖ ≤ B) →
      ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) → (∀ s ∈ Icc 0 T', weight K R (q₀ ∘ σ) M' c' Ψ s ≤ w) →
      ∀ t ∈ Icc 0 T', ‖told K R (q₀ ∘ σ) (p ∘ σ) M' c' A' Ψ t - told K R q₀ p M c A Ψ (σ t)‖ ≤ C / √K * B + C / √K ^ (n + 1) * w := by
  have y' := other_lapse o (sN.differentiable (by norm_cast; omega)) y (fun s hs => (ham_kept o y s hs).trans zero) dσ inside
  obtain ⟨C, C0, h⟩ := Anytime.any_time n o self T0 R0 y g
  obtain ⟨C', C0', h'⟩ := Anytime.any_time n (times_smooth o sN) (fun q => real_self (self q) (N q)) T0' R0 y' g'
  refine ⟨C + C', by positivity, fun K K1 Ψ cΨ so B B0 hB hB' w hw hw' t ht => ?_⟩
  obtain ⟨φ, φ0, cφ, dφ⟩ := evolves T0 (o.energy.continuous.comp_continuousOn y.cont) (told K R q₀ p M c A Ψ 0)
  have start : told K R (q₀ ∘ σ) (p ∘ σ) M' c' A' Ψ 0 = told K R q₀ p M c A Ψ 0 := by simp only [told, packet, comp_apply, σ0, M0, c0, A0]
  have a := h K K1 Ψ cΨ so B B0 hB w hw φ cφ.continuousOn (fun s hs => dφ s (Ioo_subset_Icc_self hs)) φ0 (σ t) (inside t ht)
  have d := other_time (L := L) dσ inside fun s hs => (dφ s hs).hasDerivWithinAt
  have b := h' K K1 Ψ cΨ (obeys_part (tube_part inside) (times_obeys o.even (sN.of_le (by norm_cast; omega)) so)) B B0 hB' w hw' (φ ∘ σ) (fun s hs => (d s hs).continuousWithinAt)
    (fun s hs => (d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) (by rw [comp_apply, σ0, φ0, start]) t ht
  rw [norm_sub_rev] at a
  calc _ ≤ ‖told K R (q₀ ∘ σ) (p ∘ σ) M' c' A' Ψ t - (φ ∘ σ) t‖ + ‖φ (σ t) - told K R q₀ p M c A Ψ (σ t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add b a
    _ = _ := by ring

/-! ### Part E. Many places -/

section many
variable {X : Type*} [Fintype X]

/-- Hamilton's function of the sum. If it is zero at each place, it is zero for every choice of the lapses. -/
theorem ham_total (C : X → Law ι W) (N : X → (ι → ℝ) → ℝ) (p q : ι → ℝ) : ham (total fun x => times (C x) (N x)) p q = ∑ x, N x q * ham (C x) p q := by
  rw [← Finset.sum_congr rfl fun x _ => ham_times (C x) (N x) p q]
  simp only [ham, total, Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 2
  · rw [Finset.sum_comm (s := Finset.univ (α := X))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · exact Finset.sum_comm

/-- **A state that obeys the equation at every place contains a time that runs differently at different places.** `C x` is the equation without time at the place `x`, and `N x` is any smooth lapse there. Take any history that Hamilton's equations give for this choice, and a packet that goes along it. What the state says about the content follows Schrödinger's equation with the energy `∑ x, N x • energy x`: the part of the energy that stands at the place `x` counts with the lapse at this place. `D` does not depend on the state or on `K`. -/
theorem many_times [CompleteSpace W] (n : ℕ) {C : X → Law ι W} (o : ∀ x, (C x).Smooth n) (self : ∀ x q u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiff ℝ (n + 3 : ℕ) (N x))
    {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (total fun x => times (C x) (N x)) T q₀ p M c A) :
    ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → (∀ x, Obeys (C x) K (tube T R q₀) Ψ) →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • (∑ x, N x (q₀ s) • (C x).energy (q₀ s)) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
      ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ D / √K * B + D / √K ^ (n + 1) * w := by
  obtain ⟨D, D0, h⟩ := Anytime.any_time n (total_smooth fun x => times_smooth (o x) (sN x)) (fun q u v => by
    show ⟪(∑ x, N x q • (C x).energy q) u, v⟫_ℂ = ⟪u, (∑ x, N x q • (C x).energy q) v⟫_ℂ
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun x _ => real_self (self x q) (N x q) u v) T0 R0 y g
  exact ⟨D, D0, fun K K1 Ψ cΨ so => h K K1 Ψ cΨ (every_lapse o (Historywave.tube y.cont) cΨ so sN)⟩

omit [Fintype X] in
/-- The slope of the exponential of a sum of energies that commute, each with its own number that changes. -/
theorem exp_moves [CompleteSpace W] {H : X → W →L[ℂ] W} (com : ∀ x y, Commute (H x) (H y)) {a : X → ℝ → ℂ} {a' : X → ℂ} {t : ℝ} (da : ∀ x, HasDerivAt (a x) (a' x) t) (S : Finset X) :
    HasDerivAt (fun t => NormedSpace.exp ℂ (∑ x ∈ S, a x t • H x)) ((∑ x ∈ S, a' x • H x) * NormedSpace.exp ℂ (∑ x ∈ S, a x t • H x)) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (NormedSpace.exp ℂ (0 : W →L[ℂ] W))
  | insert z S hz ih =>
    have side : ∀ (b : X → ℂ) (r : ℂ), Commute (r • H z) (∑ x ∈ S, b x • H x) := fun b r => Commute.sum_right _ _ _ fun x _ => ((com z x).smul_left r).smul_right _
    have e : ∀ t, NormedSpace.exp ℂ (∑ x ∈ insert z S, a x t • H x) = NormedSpace.exp ℂ (a z t • H z) * NormedSpace.exp ℂ (∑ x ∈ S, a x t • H x) := fun t => by
      rw [Finset.sum_insert hz, NormedSpace.exp_add_of_commute (side _ _)]
    have one : HasDerivAt (fun t => NormedSpace.exp ℂ (a z t • H z)) (a' z • (H z * NormedSpace.exp ℂ (a z t • H z))) t := (hasDerivAt_exp_smul_const' (H z) (a z t)).scomp t (da z)
    have c : Commute (NormedSpace.exp ℂ (a z t • H z)) (∑ x ∈ S, a' x • H x) := (side a' (a z t)).exp_left ℂ
    have m := one.mul ih
    simp only [e]
    refine m.congr_deriv ?_
    rw [← mul_assoc, c.eq, Finset.sum_insert hz, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]

/-- **The content at each place gets older by the sum of the lapse there.** Let the energies `H x` at the places be fixed and commute. Then what the state says is, up to the error, the product over the places of `exp (- i τ x H x)` on the start, where `τ x` is the integral of the lapse at the place `x` along the history. -/
theorem ages [CompleteSpace W] (n : ℕ) {C : X → Law ι W} (o : ∀ x, (C x).Smooth n) {H : X → W →L[ℂ] W} (is : ∀ x q, (C x).energy q = H x) (self : ∀ x u v, ⟪H x u, v⟫_ℂ = ⟪u, H x v⟫_ℂ) (com : ∀ x y, Commute (H x) (H y))
    {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiff ℝ (n + 3 : ℕ) (N x))
    {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (total fun x => times (C x) (N x)) T q₀ p M c A) :
    ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → (∀ x, Obeys (C x) K (tube T R q₀) Ψ) →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - (Finset.univ.noncommProd (fun x => NormedSpace.exp ℂ (-(Complex.I * ((∫ s in (0 : ℝ)..t, N x (q₀ s) : ℝ) : ℂ)) • H x))
          fun x _ z _ _ => (((com x z).smul_left _).smul_right _).exp ℂ) (told K R q₀ p M c A Ψ 0)‖ ≤ D / √K * B + D / √K ^ (n + 1) * w := by
  obtain ⟨D, D0, h⟩ := many_times n o (fun x q u v => by rw [is]; exact self x u v) sN T0 R0 y g
  refine ⟨D, D0, fun K K1 Ψ cΨ so B B0 hB w hw t ht => ?_⟩
  -- The path of the heavy variables, at rest before the start and after the end.
  let r : X → ℝ → ℝ := fun x s => N x (q₀ (projIcc 0 T T0 s))
  have cr : ∀ x, Continuous (r x) := fun x => (sN x).continuous.comp ((continuousOn_iff_continuous_restrict.mp y.cont).comp continuous_projIcc)
  let a : X → ℝ → ℂ := fun x t => -(Complex.I * ((∫ s in (0 : ℝ)..t, r x s : ℝ) : ℂ))
  have da : ∀ x t, HasDerivAt (a x) (-(Complex.I * (r x t : ℂ))) t := fun x t =>
    (((intervalIntegral.integral_hasDerivAt_right ((cr x).intervalIntegrable _ _) (cr x).stronglyMeasurable.stronglyMeasurableAtFilter (cr x).continuousAt).ofReal_comp).const_mul Complex.I).neg
  have dφ : ∀ s, HasDerivAt (fun t => NormedSpace.exp ℂ (∑ x, a x t • H x) (told K R q₀ p M c A Ψ 0)) (((∑ x, (-(Complex.I * (r x s : ℂ))) • H x) * NormedSpace.exp ℂ (∑ x, a x s • H x)) (told K R q₀ p M c A Ψ 0)) s := fun s =>
    (((ContinuousLinearMap.apply ℂ W (told K R q₀ p M c A Ψ 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (exp_moves com (fun x => da x s) Finset.univ))
  have key := h K K1 Ψ cΨ so B B0 hB w hw _ (fun s _ => (dφ s).continuousAt.continuousWithinAt) (fun s hs => (dφ s).congr_deriv ?_) (by simp [a]) t ht
  · have e : ∀ x, a x t = -(Complex.I * ((∫ s in (0 : ℝ)..t, N x (q₀ s) : ℝ) : ℂ)) := fun x => by
      have : ∫ s in (0 : ℝ)..t, r x s = ∫ s in (0 : ℝ)..t, N x (q₀ s) := intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        show N x (q₀ (projIcc 0 T T0 s)) = _
        rw [projIcc_of_mem T0 ⟨hs.1, hs.2.trans ht.2⟩]
      simp only [a, this]
    rw [NormedSpace.exp_sum_of_commute (𝕂 := ℂ) Finset.univ (fun x => a x t • H x) fun x _ z _ _ => ((com x z).smul_left _).smul_right _] at key
    simpa only [e] using key
  · have hs' := Ioo_subset_Icc_self hs
    have e : ∀ x, r x s = N x (q₀ s) := fun x => by
      show N x (q₀ (projIcc 0 T T0 s)) = _
      rw [projIcc_of_mem T0 hs']
    rw [ContinuousLinearMap.mul_apply]
    simp only [e, is, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, Finset.smul_sum, neg_smul, Finset.sum_neg_distrib, mul_smul, Complex.coe_smul]
end many

#print axioms hill_smooth
#print axioms twice_smooth
#print axioms times_smooth
#print axioms turn_times
#print axioms test_times
#print axioms times_obeys
#print axioms total_smooth
#print axioms turn_total
#print axioms total_obeys
#print axioms every_lapse
#print axioms lapse_all
#print axioms ham_times
#print axioms speed_times
#print axioms hill_times
#print axioms path
#print axioms ham_path
#print axioms ham_kept
#print axioms other_lapse
#print axioms other_time
#print axioms obeys_part
#print axioms tube_part
#print axioms real_self
#print axioms evolves
#print axioms same_age
#print axioms ham_total
#print axioms many_times
#print axioms exp_moves
#print axioms ages
end Anylapse
