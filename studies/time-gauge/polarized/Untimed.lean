import Dials
import Chosen

/- **Time from the clocks alone.** Here the state of the whole contains no time. It is one superposition of the geometry and the clocks over many moments, and nothing in it says which moment is which. The clocks have dials with many marks. The only question that one may ask is what the clocks show together. With almost certainty their joint readings lie on the curve that the proper times of the spacetime trace out. Every moment of the superposition is there with its own probability. Two different spacetimes give different joint readings for some pair of clocks, so the readings alone tell which spacetime it is. -/
namespace Untimed
open Swaps hiding turn
open Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Definite Readings Superposed Chosen Dials
open Filter Topology Asymptotics
open scoped InnerProductSpace

section dials
variable {m : ℕ} (K : ℕ) (P : ℝ)

/-- The energies of clocks with `K` equal steps. The hand goes around once in the proper time `P`. -/
noncomputable def ladder (l : Fin m → Fin K) (j : Fin m) : ℝ := 2 * Real.pi * l j / P

/-- At the start all energies have the same amplitude, and each hand is at one quarter of the dial. -/
noncomputable def ready (l : Fin m → Fin K) : ℂ := ∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * (1 / 4 : ℝ)))

/-- The proper time since the start for each mark. -/
noncomputable def reading (d : Fin K) : ℝ := P * (d / K - 1 / 4)

/-- The joint readings that are equal to `s` up to `δ`. -/
def near (s : Fin m → ℝ) (δ : ℝ) : Set (Fin m → Fin K) := {d | ∀ j, |reading K P (d j) - s j| ≤ δ}

/-- The joint readings that lie on the curve `s` up to `δ`. -/
def along (s : ℝ → Fin m → ℝ) (δ : ℝ) : Set (Fin m → Fin K) := {d | ∃ T, 0 ≤ T ∧ d ∈ near K P (s T) δ}

/-- After the proper times `s` the hands have moved by `s / P`. -/
theorem moved (s : Fin m → ℝ) (v : Space) : beside (after (ladder K P) s (ready K)) v = hands K (fun j => 1 / 4 + s j / P) v := by
  ext l
  show (Complex.exp (-Complex.I * (∑ j, ladder K P l j * s j : ℝ)) * ready K l) • v = (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * (1 / 4 + s j / P)))) • v
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ready, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : Complex.exp (-Complex.I * (ladder K P l j * s j : ℝ)) = turn (-(l j * (s j / P))) := by
    rw [turn, ladder]
    congr 1
    push_cast
    ring
  rw [e, mul_left_comm, ← turn_add]
  exact congrArg (fun x => (((√K)⁻¹ : ℝ) : ℂ) * turn x) (by ring)

/-- Readings near to one point are not near to a point far from it. -/
theorem near_apart {s t : Fin m → ℝ} {δ : ℝ} (h : ∃ j, 2 * δ < |t j - s j|) : near K P s δ ⊆ (near K P t δ)ᶜ := fun d hd hd' => by
  obtain ⟨j, hj⟩ := h
  have a := hd j
  have b := hd' j
  rw [abs_sub_comm] at b
  have := abs_sub_le (t j) (reading K P (d j)) (s j)
  linarith
end dials

/-- **What the whole shows without a time.** The points `s i` are the readings at the moments of the superposition, and `w i` are the amplitudes. First: every set that holds the readings near to all these points has almost the full probability. Second: the readings near to a point that is far from the others have the probability `‖w i‖²`. Third: readings far from all these points almost never occur. The length of the state is almost one. -/
structure Shows {m K : ℕ} (P : ℝ) {ι : Type*} (s : ι → Fin m → ℝ) (w : ι → ℂ) (δ η : ℝ) (Ψ : World (Fin m → Fin K)) : Prop where
  size : |‖Ψ‖ ^ 2 - 1| ≤ η
  all : ∀ E, (∀ i, near K P (s i) δ ⊆ E) → 1 - η ≤ chance E Ψ
  each : ∀ i, (∀ k, k ≠ i → ∃ j, 2 * δ < |s i j - s k j|) → |chance (near K P (s i) δ) Ψ - ‖w i‖ ^ 2| ≤ η
  never : ∀ t : Fin m → ℝ, (∀ k, ∃ j, 2 * δ < |t j - s k j|) → chance (near K P t δ) Ψ ≤ η

section read
variable {m : ℕ} {ι : Type*} [Fintype ι] {s : ι → Fin m → ℝ} {w : ι → ℂ}

/-- **Dials with many marks read a superposition of moments.** The geometry may have changed from one moment to the other. -/
theorem read (s0 : ∀ i j, 0 ≤ s i j) (free : ∀ i k, i ≠ k → ∃ j, s i j ≠ s k j) (total : ∑ i, ‖w i‖ ^ 2 = 1) {δ P : ℝ} (δ0 : 0 < δ) (δP : 4 * δ ≤ P) (sP : ∀ i j, 2 * s i j ≤ P) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ K : ℕ in atTop, ∃ e, 0 < e ∧ ∀ v : ι → Space, (∀ i, ‖v i‖ = 1) → ∀ x : ι → World (Fin m → Fin K), (∀ i, ‖x i - hands K (fun j => 1 / 4 + s i j / P) (v i)‖ ≤ e) → Shows P s w δ η (∑ i, w i • x i) := by
  have P0 : 0 < P := by linarith
  set W := ∑ i, ‖w i‖
  have W1 : 1 ≤ W ^ 2 := by
    rw [← total]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  have W0 : 0 < W ^ 2 := by linarith
  let κ := min η 1
  have κ0 : 0 < κ := lt_min η0 one_pos
  let e := κ / (56 * W ^ 2)
  have e0 : 0 < e := by positivity
  have small : ∀ k : ℝ, Tendsto (fun K : ℕ => k * (K : ℝ)⁻¹) atTop (𝓝 0) := fun k => by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul k
  have r1 : δ / P ≤ 1 / 4 := by rw [div_le_iff₀ P0]; linarith
  have t0 : ∀ i j, 0 ≤ s i j / P := fun i j => div_nonneg (s0 i j) P0.le
  have t1 : ∀ i j, s i j / P ≤ 1 / 2 := fun i j => by rw [div_le_iff₀ P0]; linarith [sP i j]
  have far : ∀ᶠ K : ℕ in atTop, ∀ i k, i ≠ k → ∀ v v' : Space, ‖v‖ = 1 → ‖v'‖ = 1 → ‖⟪hands K (fun j => 1 / 4 + s i j / P) v, hands K (fun j => 1 / 4 + s k j / P) v'⟫_ℂ‖ ≤ e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases h : i = k
    · exact Eventually.of_forall fun K n => absurd h n
    obtain ⟨j, hj⟩ := free i k h
    have q0 : 0 < |s i j / P - s k j / P| := by rw [← sub_div]; exact abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hj) P0.ne')
    have q1 : |s i j / P - s k j / P| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [t0 i j, t1 k j], by linarith [t0 k j, t1 i j]⟩
    filter_upwards [(small (2 * |s i j / P - s k j / P|)⁻¹).eventually_le_const e0, eventually_gt_atTop 0] with K hK K0 _ v v' hv hv'
    have a := hands_apart (t := fun j => 1 / 4 + s i j / P) (t' := fun j => 1 / 4 + s k j / P) K0 q0 j (by simp) (by simp only [add_sub_add_left_eq_sub]; linarith) v v'
    rw [hv, hv', mul_one, mul_one] at a
    refine a.trans (le_trans (le_of_eq ?_) hK)
    rw [one_div, mul_inv]
  filter_upwards [(small (m / (4 * (δ / P) ^ 2))).eventually_le_const (by positivity : 0 < e ^ 2), far, eventually_gt_atTop 0] with K hK far K0
  refine ⟨e, e0, fun v hv x hx => ?_⟩
  have inside : ∀ i, ‖out (near K P (s i) δ) (hands K (fun j => 1 / 4 + s i j / P) (v i))‖ ≤ e := fun i => by
    have a := hands_out (t := fun j => 1 / 4 + s i j / P) (D := near K P (s i) δ) K0 (by positivity : 0 < δ / P) (fun j => by linarith [t0 i j]) (fun j => by linarith [t1 i j]) (v i) fun d hd j => by
      have h := hd j
      have q : reading K P (d j) - s i j = P * ((d j : ℝ) / K - (1 / 4 + s i j / P)) := by rw [reading]; field_simp; ring
      rw [q, abs_mul, abs_of_pos P0]
      calc P * |(d j : ℝ) / K - (1 / 4 + s i j / P)| ≤ P * (δ / P) := mul_le_mul_of_nonneg_left h P0.le
        _ = δ := mul_div_cancel₀ _ P0.ne'
    rw [hv i, one_pow, mul_one] at a
    refine (sq_le_sq₀ (norm_nonneg _) e0.le).mp (a.trans (le_trans (le_of_eq ?_) hK))
    rw [← div_div, div_eq_mul_inv _ (K : ℝ)]
  have sm : 56 * W ^ 2 * e ≤ κ := (mul_div_cancel₀ κ (by positivity)).le
  have one : ∀ i, ‖hands K (fun j => 1 / 4 + s i j / P) (v i)‖ = 1 := fun i => (hands_norm K0 _ (v i)).trans (hv i)
  have e1 : e ≤ 1 := by nlinarith [min_le_right η 1, mul_le_mul_of_nonneg_right W1 e0.le]
  obtain ⟨a, b, c⟩ := whole_chance (D := fun i => near K P (s i) δ) K0 e0.le one hx inside (fun i k h => far i k h _ _ (hv i) (hv k)) total (min_le_right η 1) sm
  have big := (whole (D := fun i => near K P (s i) δ) K0 e0.le e1 one hx inside (fun i k h => far i k h _ _ (hv i) (hv k)) total).1
  have κη : κ ≤ η := min_le_left _ _
  refine ⟨big.trans ?_, fun E h => by linarith [a E h], fun i h => (b i _ subset_rfl fun k n => near_apart K P (h k n)).trans κη, fun t h => (c _ fun k => near_apart K P (h k)).trans κη⟩
  show 4 * W ^ 2 * e ≤ η
  have : 0 ≤ W ^ 2 * e := by positivity
  linarith
end read

section state
variable {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ι : Type*} [Fintype ι]

/-- **The state without a time.** It is the superposition with the amplitudes `w i` of the geometry and the clocks at the moments `T i`. No part of the state records the moment. -/
noncomputable def history (u : ℝ → Waves) (K : ℕ) (P : ℝ) (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (n : ℕ) (T : ι → ℝ) (w : ι → ℂ) (c : ℝ) : World (Fin m → Fin K) :=
  ∑ i, w i • evolve hb N Λ ρ (T i) n (ladder K P) c (beside (ready K) (unit u c))

include g

/-- At each of the moments the hands are where the proper times put them. -/
theorem snapshots {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) {T : ι → ℝ} (T0 : ∀ i, 0 ≤ T i) (K : ℕ) (P : ℝ) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ∀ i,
      ‖evolve hb N Λ ρ (T i) n (ladder K P) c (beside (ready K) (unit u c)) - hands K (fun j => 1 / 4 + proper H γ (ρ j) (T i) / P) (unit u c)‖ ≤ η := by
  filter_upwards [eventually_all.mpr fun i => clocks_show g hb ρ0 (ladder K P) (ready K) (T0 i) η0] with n h
  filter_upwards [eventually_all.mpr h] with N h
  filter_upwards [eventually_all.mpr h] with Λ h
  filter_upwards [eventually_all.mpr h] with c h i
  have e : evolve hb N Λ ρ (T i) n (ladder K P) c (beside (ready K) (unit u c)) - hands K (fun j => 1 / 4 + proper H γ (ρ j) (T i) / P) (unit u c) = ((‖u c‖⁻¹ : ℝ) : ℂ) • (evolve hb N Λ ρ (T i) n (ladder K P) c (beside (ready K) (into (u c))) - beside (after (ladder K P) (fun j => proper H γ (ρ j) (T i)) (ready K)) (into (u c))) := by
    rw [← moved, unit, beside_smul, beside_smul, smul_sub]
    exact congrArg (· - _) ((motion hb N Λ ρ (T i) n (ladder K P) c).map_smul _ _)
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rcases (norm_nonneg (u c)).eq_or_lt with z | z
  · rw [← z]; simpa using η0.le
  · calc ‖u c‖⁻¹ * _ ≤ ‖u c‖⁻¹ * (η * ‖u c‖) := mul_le_mul_of_nonneg_left (h i) (by positivity)
      _ = η := by field_simp
end state

theorem proper_start (H γ : ℝ → ℝ → ℝ) (ρ : ℝ) : proper H γ ρ 0 = 0 := by simp [proper]

theorem proper_nonneg {H γ : ℝ → ℝ → ℝ} {ρ : ℝ} (h : Continuous fun τ => H τ ρ + γ τ ρ) {T : ℝ} (T0 : 0 ≤ T) : 0 ≤ proper H γ ρ T := by
  rw [← proper_start H γ ρ]
  exact (proper_up h).monotone T0

section all
variable {S : Type*} [Fintype S] {u : S → ℝ → Waves} {M : S → Bool → Bool → ℝ → ℂ} {E : S → ℝ} {H γ : S → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ι : S → Type*} [∀ k, Fintype (ι k)] {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) {T : ∀ k, ι k → ℝ} (T0 : ∀ k i, 0 ≤ T k i)
include g ρ0 T0

/-- One motion of the geometry and the clocks serves for all the spacetimes and all the moments. -/
theorem common (K : ℕ) (P : ℝ) : ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ η : ℝ, 0 < η → ∀ᶠ c in atTop, ∀ k i,
    ‖evolve hb (N c) (Λ c) ρ (T k i) (n c) (ladder K P) c (beside (ready K) (unit (u k) c)) - hands K (fun j => 1 / 4 + proper (H k) (γ k) (ρ j) (T k i) / P) (unit (u k) c)‖ ≤ η := by
  obtain ⟨n, N, Λ, a, b, d, h⟩ := path (f := fun n N Λ c => ‖fun x : (k : S) × ι k => evolve hb N Λ ρ (T x.1 x.2) n (ladder K P) c (beside (ready K) (unit (u x.1) c)) - hands K (fun j => 1 / 4 + proper (H x.1) (γ x.1) (ρ j) (T x.1 x.2) / P) (unit (u x.1) c)‖) (g := fun _ => 1) (fun c => zero_le_one) fun η η0 => by
    filter_upwards [eventually_all.mpr fun k => snapshots (g k) hb ρ0 (T0 k) K P η0] with n h
    filter_upwards [eventually_all.mpr h] with N h
    filter_upwards [eventually_all.mpr h] with Λ h
    filter_upwards [eventually_all.mpr h] with c h
    rw [mul_one]
    exact (pi_norm_le_iff_of_nonneg η0.le).mpr fun x => h x.1 x.2
  refine ⟨n, N, Λ, a, b, d, fun η η0 => (h η η0).mono fun c h k i => ?_⟩
  rw [mul_one] at h
  exact (pi_norm_le_iff_of_nonneg η0.le).mp h ⟨k, i⟩

/-- **Quantum clocks without a time.** Take any finite number of states with definite geometries, one set of clocks at places away from the axis, and for each state finitely many different moments with any amplitudes. Let the dials have enough marks, and let the waves be large. Then the superposition of the moments shows this: the joint readings lie on the curve of the proper times, each moment has its probability at its own point of the curve, and points far from all of them have none. The clocks and their law of motion are the same for all the states. -/
theorem relations (j : Fin m) (inj : ∀ k, Function.Injective (T k)) {w : ∀ k, ι k → ℂ} (total : ∀ k, ∑ i, ‖w k i‖ ^ 2 = 1) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ P, 0 < P ∧ ∀ η : ℝ, 0 < η → ∀ᶠ K : ℕ in atTop, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ᶠ c in atTop, ∀ k,
      Shows P (fun i j => proper (H k) (γ k) (ρ j) (T k i)) (w k) δ η (history hb (u k) K P (N c) (Λ c) ρ (n c) (T k) (w k) c) ∧
        1 - η ≤ chance (along K P (fun T j => proper (H k) (γ k) (ρ j) T) δ) (history hb (u k) K P (N c) (Λ c) ρ (n c) (T k) (w k) c) := by
  have s0 : ∀ k i j, 0 ≤ proper (H k) (γ k) (ρ j) (T k i) := fun k i j => proper_nonneg ((g k).smooth (ρ0 j)) (T0 k i)
  let P := 4 * δ + ∑ k, ∑ i, ∑ j, 2 * proper (H k) (γ k) (ρ j) (T k i)
  have sum0 : 0 ≤ ∑ k, ∑ i, ∑ j, 2 * proper (H k) (γ k) (ρ j) (T k i) := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by linarith [s0 k i j]
  have sP : ∀ k i j, 2 * proper (H k) (γ k) (ρ j) (T k i) ≤ P := fun k i j => by
    have a := Finset.single_le_sum (f := fun j => 2 * proper (H k) (γ k) (ρ j) (T k i)) (fun j _ => by linarith [s0 k i j]) (Finset.mem_univ j)
    have b := Finset.single_le_sum (f := fun i => ∑ j, 2 * proper (H k) (γ k) (ρ j) (T k i)) (fun i _ => Finset.sum_nonneg fun j _ => by linarith [s0 k i j]) (Finset.mem_univ i)
    have c := Finset.single_le_sum (f := fun k => ∑ i, ∑ j, 2 * proper (H k) (γ k) (ρ j) (T k i)) (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by linarith [s0 k i j]) (Finset.mem_univ k)
    have := (a.trans b).trans c
    show _ ≤ 4 * δ + _
    linarith
  have δP : 4 * δ ≤ P := le_add_of_nonneg_right sum0
  refine ⟨P, by linarith, fun η η0 => ?_⟩
  have all := eventually_all.mpr fun k => read (s0 k) (fun i i' h => ⟨j, fun e => h (inj k ((proper_up ((g k).smooth (ρ0 j))).injective e))⟩) (total k) δ0 δP (sP k) η0
  filter_upwards [all] with K all
  choose e e0 all using all
  obtain ⟨n, N, Λ, x, y, z, h⟩ := common g hb ρ0 T0 K P
  refine ⟨n, N, Λ, x, y, z, ?_⟩
  filter_upwards [eventually_all.mpr fun k => h (e k) (e0 k), eventually_all.mpr fun k => unit_norm (g k).there] with c h one k
  have sh := all k (fun _ => unit (u k) c) (fun _ => one k) (fun i => evolve hb (N c) (Λ c) ρ (T k i) (n c) (ladder K P) c (beside (ready K) (unit (u k) c))) fun i => h k k i
  exact ⟨sh, sh.all _ fun i d hd => ⟨T k i, T0 k i, hd⟩⟩
end all

section tells
variable {H γ H' γ' : ℝ → ℝ → ℝ} (smooth : ∀ {ρ : ℝ}, 0 < ρ → Continuous fun τ => H τ ρ + γ τ ρ) (smooth' : ∀ {ρ : ℝ}, 0 < ρ → Continuous fun τ => H' τ ρ + γ' τ ρ)
include smooth smooth'

/-- **Two clocks are enough.** Suppose that the moments of two spacetimes cannot be matched so that all clocks show the same. Then there are two clocks and a joint reading of them that occurs in the first spacetime, and that never occurs in the second one, not even nearly. -/
theorem two_clocks (no : ¬ ∃ θ : ℝ → ℝ, ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper H' γ' ρ (θ T) = proper H γ ρ T) :
    ∃ ρ : Fin 2 → ℝ, (∀ j, 0 < ρ j) ∧ ∃ T, 0 ≤ T ∧ ∃ δ, 0 < δ ∧ ∀ T', 0 ≤ T' → ∃ j, 2 * δ < |proper H γ (ρ j) T - proper H' γ' (ρ j) T'| := by
  by_contra never
  push_neg at never
  have close : ∀ ρ, 0 < ρ → ∀ ρ', 0 < ρ' → ∀ T, 0 ≤ T → ∀ δ, 0 < δ → ∃ T', 0 ≤ T' ∧ |proper H γ ρ T - proper H' γ' ρ T'| ≤ 2 * δ ∧ |proper H γ ρ' T - proper H' γ' ρ' T'| ≤ 2 * δ := fun ρ r ρ' r' T t δ d => by
    obtain ⟨T', t', h⟩ := never ![ρ, ρ'] (fun j => by fin_cases j <;> assumption) T t δ d
    exact ⟨T', t', h 0, h 1⟩
  have cont : ∀ {ρ : ℝ}, 0 < ρ → Continuous (proper H' γ' ρ) := fun r => continuous_iff_continuousAt.mpr fun t => (proper_rate (smooth' r) t).continuousAt
  have exact : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → ∃ T', proper H' γ' 1 T' = proper H γ 1 T ∧ proper H' γ' ρ T' = proper H γ ρ T := fun ρ r T t => by
    have up := proper_up (smooth one_pos) (lt_add_one T)
    obtain ⟨T₂, t₂, h, -⟩ := close 1 one_pos 1 one_pos (T + 1) (by linarith) ((proper H γ 1 (T + 1) - proper H γ 1 T) / 4) (by linarith)
    have over : proper H γ 1 T + (proper H γ 1 (T + 1) - proper H γ 1 T) / 2 ≤ proper H' γ' 1 T₂ := by linarith [(abs_le.mp h).2]
    obtain ⟨X, hX, least⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr t₂) (f := fun T' => |proper H γ 1 T - proper H' γ' 1 T'| + |proper H γ ρ T - proper H' γ' ρ T'|) (((continuous_const.sub (cont one_pos)).abs.add (continuous_const.sub (cont r)).abs).continuousOn)
    have zero : |proper H γ 1 T - proper H' γ' 1 X| + |proper H γ ρ T - proper H' γ' ρ X| ≤ 0 := by
      refine le_of_forall_pos_le_add fun x x0 => ?_
      obtain ⟨T', t', h1, h2⟩ := close 1 one_pos ρ r T t (min (x / 4) ((proper H γ 1 (T + 1) - proper H γ 1 T) / 8)) (lt_min (by positivity) (by linarith))
      have m1 := min_le_left (x / 4) ((proper H γ 1 (T + 1) - proper H γ 1 T) / 8)
      have m2 := min_le_right (x / 4) ((proper H γ 1 (T + 1) - proper H γ 1 T) / 8)
      have below : T' ≤ T₂ := (proper_up (smooth' one_pos)).le_iff_le.mp (by linarith [(abs_le.mp h1).1])
      have := least (Set.mem_Icc.mpr ⟨t', below⟩)
      simp only [Set.mem_setOf_eq] at this
      linarith
    have a := abs_nonneg (proper H γ 1 T - proper H' γ' 1 X)
    have b := abs_nonneg (proper H γ ρ T - proper H' γ' ρ X)
    exact ⟨X, (sub_eq_zero.mp (abs_eq_zero.mp (by linarith))).symm, (sub_eq_zero.mp (abs_eq_zero.mp (by linarith))).symm⟩
  choose! θ one all using exact
  refine no ⟨θ 1, fun ρ r T t => ?_⟩
  rw [← all ρ r T t]
  exact congrArg _ ((proper_up (smooth' one_pos)).injective ((one 1 one_pos T t).trans (one ρ r T t).symm))
end tells

/-- **The readings alone tell two spacetimes apart.** There are two clocks at rest and a joint reading with the following property. Take any superposition of moments in the first spacetime that contains one certain moment, and any superposition of moments in the second one. Use the same clocks with the same law of motion in both. In the first the joint reading has the probability that belongs to the moment. In the second its probability goes to zero. No one has to say at which time the clocks are read. -/
def Tells {b : ℝ} (hb : 1 / 2 < b) (u : Bool → ℝ → Waves) (H γ : ℝ → ℝ → ℝ) : Prop :=
  ∃ ρ : Fin 2 → ℝ, (∀ j, 0 < ρ j) ∧ ∃ T₁, 0 ≤ T₁ ∧ ∃ δ, 0 < δ ∧ ∀ (ι : Bool → Type) [∀ k, Fintype (ι k)] (T : ∀ k, ι k → ℝ) (w : ∀ k, ι k → ℂ), (∀ k i, 0 ≤ T k i) → (∀ k, Function.Injective (T k)) → (∀ k, ∑ i, ‖w k i‖ ^ 2 = 1) →
    ∀ i₁, T true i₁ = T₁ → (∀ i, i ≠ i₁ → ∃ j, 2 * δ < |proper H γ (ρ j) T₁ - proper H γ (ρ j) (T true i)|) →
      ∃ P, 0 < P ∧ ∀ η : ℝ, 0 < η → ∀ᶠ K : ℕ in atTop, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ᶠ c in atTop,
        |chance (near K P (fun j => proper H γ (ρ j) T₁) δ) (history hb (u true) K P (N c) (Λ c) ρ (n c) (T true) (w true) c) - ‖w true i₁‖ ^ 2| ≤ η ∧
          chance (near K P (fun j => proper H γ (ρ j) T₁) δ) (history hb (u false) K P (N c) (Λ c) ρ (n c) (T false) (w false) c) ≤ η

theorem readings_tell {u : Bool → ℝ → Waves} {M : Bool → Bool → Bool → ℝ → ℂ} {E : Bool → ℝ} {H γ : Bool → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (no : ¬ ∃ θ : ℝ → ℝ, ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper (H false) (γ false) ρ (θ T) = proper (H true) (γ true) ρ T) {b : ℝ} (hb : 1 / 2 < b) :
    Tells hb u (H true) (γ true) := by
  obtain ⟨ρ, ρ0, T₁, t₁, δ, δ0, apart⟩ := two_clocks (g true).smooth (g false).smooth no
  refine ⟨ρ, ρ0, T₁, t₁, δ, δ0, fun ι _ T w T0 inj total i₁ e sep => ?_⟩
  obtain ⟨P, P0, h⟩ := relations g hb ρ0 T0 0 inj total δ0
  refine ⟨P, P0, fun η η0 => (h η η0).mono fun K h => ?_⟩
  obtain ⟨n, N, Λ, x, y, z, h⟩ := h
  refine ⟨n, N, Λ, x, y, z, h.mono fun c h => ⟨?_, (h false).1.never _ fun i => apart _ (T0 false i)⟩⟩
  have := (h true).1.each i₁ (by rw [e]; exact sep)
  rwa [e] at this

/-- **Two different spacetimes with both polarizations** are told apart by the readings of two clocks, without any time. -/
theorem tells_turned {α ν α' ν' : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (α0' : 0 < α') (ν0' : 0 < ν') (ne : (α, ν) ≠ (α', ν')) {b : ℝ} (hb : 1 / 2 < b) : Tells hb (fun k => if k then states α ν else states α' ν') (Entire.height α ν) fun τ ρ => Tempo.tempo α ν ρ τ :=
  readings_tell (M := fun k => if k then Rated.axial α ν else Rated.axial α' ν') (E := fun k => if k then Priced.worth α ν else Priced.worth α' ν')
    (H := fun k => if k then Entire.height α ν else Entire.height α' ν') (γ := fun k => if k then fun τ ρ => Tempo.tempo α ν ρ τ else fun τ ρ => Tempo.tempo α' ν' ρ τ)
    (fun k => by cases k; exacts [turned_known α0' ν0', turned_known α0 ν0]) (fun ⟨θ, h⟩ => ne (by obtain ⟨a, b, -⟩ := relations_fix α0 ν0 α0' ν0' h; rw [a, b])) hb

/-- **Two different spacetimes with any numbers of pulses** are told apart by the readings of two clocks, without any time. -/
theorem tells_pulses {Q Q' : List (ℂ × ℝ)} {ξ ξ' : ℝ} (ξ0 : 0 < ξ) (hQ : ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2) (ξ0' : 0 < ξ') (hQ' : ∀ p ∈ Q', ξ' ≤ p.1.re ∧ 0 ≤ p.2) (ne : Curvature.metric (tall Q) (quick Q) ≠ Curvature.metric (tall Q') (quick Q')) {b : ℝ} (hb : 1 / 2 < b) : Tells hb (fun k => if k then train Q else train Q') (tall Q) (quick Q) :=
  readings_tell (M := fun k => if k then Firm.shaped (Fleet.tones Q) else Firm.shaped (Fleet.tones Q')) (E := fun k => if k then Fleet.energy Q else Fleet.energy Q')
    (H := fun k => if k then tall Q else tall Q') (γ := fun k => if k then quick Q else quick Q')
    (fun k => by cases k; exacts [train_known ξ0' hQ', train_known ξ0 hQ]) (fun ⟨_, h⟩ => ne (pulses_fix (positive ξ0 hQ) (positive ξ0' hQ') h).1.symm) hb

#print axioms moved
#print axioms near_apart
#print axioms read
#print axioms snapshots
#print axioms proper_start
#print axioms proper_nonneg
#print axioms common
#print axioms relations
#print axioms two_clocks
#print axioms readings_tell
#print axioms tells_turned
#print axioms tells_pulses
end Untimed
