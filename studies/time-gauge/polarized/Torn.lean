import Cuts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/- **No sharp ends, second part: no operator at all.** Average the square of the rate of a watch on the axis over time, with a positive weight that vanishes on some stretch of time. In every state the average has a mean value. But there are states with lengths that go to zero, whose averages settle and yet do not go to zero. So these mean values belong to no operator. -/
namespace Torn
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Pulse Meek Blur Lone Cuts
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- What is made from such combinations changes continuously and is bounded. -/
theorem seen {V : Set ℂ} {f : ℂ → Acts} (h : Tied V f) (F : Acts →ₗ[ℂ] Waves) : ContinuousOn (fun ζ => F (f ζ)) V ∧ ∃ C, ∀ ζ ∈ V, ‖F (f ζ)‖ ≤ C := by
  induction h with
  | const s => exact ⟨continuousOn_const, ‖F s‖, fun _ _ => le_rfl⟩
  | add _ _ hf hg =>
    obtain ⟨cf, C, hC⟩ := hf
    obtain ⟨cg, D, hD⟩ := hg
    simp only [map_add]
    exact ⟨cf.add cg, C + D, fun ζ h => (norm_add_le _ _).trans (add_le_add (hC ζ h) (hD ζ h))⟩
  | smul hm _ hf =>
    obtain ⟨cf, C, hC⟩ := hf
    obtain ⟨dm, D, hD⟩ := hm
    simp only [map_smul]
    exact ⟨dm.continuousOn.smul cf, D * C, fun ζ h => by
      rw [norm_smul]
      exact mul_le_mul (hD ζ h) (hC ζ h) (norm_nonneg _) ((norm_nonneg _).trans (hD ζ h))⟩
  | same _ e hf =>
    obtain ⟨cf, C, hC⟩ := hf
    exact ⟨cf.congr fun ζ h => by rw [e ζ h], C, fun ζ h => by rw [← e ζ h]; exact hC ζ h⟩

/-- What an instant sees of a state changes continuously with the instant and stays bounded. -/
theorem feel_tame (a c : Bool) (u : Deep (1 / 2)) : Continuous (fun w => feel a c w u) ∧ ∃ C, ∀ w, ‖feel a c w u‖ ≤ C := by
  obtain ⟨k, hk, q, _, hq, _⟩ := common u u
  obtain ⟨s, hs⟩ := state_surjective q
  have e : ∀ w : ℝ, feel a c w u = (slide k).comp (state : Acts →ₗ[ℂ] Waves) (wipe a c ((w : ℂ) * Complex.I + k.1) s) := fun w => by
    rw [feel_eq a c w u hk hq, ← hs]
    rfl
  obtain ⟨cont, C, hC⟩ := seen ((Tied.const (V := {ζ : ℂ | 1 / 2 ≤ ζ.re}) s).wipe (y := fun ζ => ζ) differentiableOn_id (fun _ h => h) a c) ((slide k).comp (state : Acts →ₗ[ℂ] Waves))
  have i : ∀ w : ℝ, (w : ℂ) * Complex.I + k.1 ∈ {ζ : ℂ | 1 / 2 ≤ ζ.re} := fun w => by
    show 1 / 2 ≤ ((w : ℂ) * Complex.I + k.1).re
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add]
    exact hk.le
  simp only [e]
  exact ⟨cont.comp_continuous (by fun_prop) i, C, fun w => hC _ (i w)⟩

/-- Three states side by side. -/
abbrev Three : Type := PiLp 2 fun _ : Fin 3 => Space

noncomputable def trio (x y z : Space) : Three := WithLp.toLp 2 ![x, y, z]

theorem trio_inner (x y z x' y' z' : Space) : ⟪trio x y z, trio x' y' z'⟫_ℂ = ⟪x, x'⟫_ℂ + ⟪y, y'⟫_ℂ + ⟪z, z'⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  rfl

theorem trio_norm (x y z : Space) : ‖trio x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  rfl

theorem trio_surj (e : Three) : ∃ x y z, e = trio x y z := ⟨e 0, e 1, e 2, PiLp.ext fun i => by fin_cases i <;> rfl⟩

theorem trio_add (x y z x' y' z' : Space) : trio x y z + trio x' y' z' = trio (x + x') (y + y') (z + z') := PiLp.ext fun i => by fin_cases i <;> rfl

theorem trio_smul (k : ℂ) (x y z : Space) : k • trio x y z = trio (k • x) (k • y) (k • z) := PiLp.ext fun i => by fin_cases i <;> rfl

theorem trio_continuous {x y z : ℝ → Space} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) : Continuous fun t => trio (x t) (y t) (z t) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem trio_bound (x y z : Space) : ‖trio x y z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [trio_norm]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y), mul_nonneg (norm_nonneg x) (norm_nonneg z), mul_nonneg (norm_nonneg y) (norm_nonneg z)]

theorem fair_trio {X Y Z : ℂ → Space} (hX : Fair X) (hY : Fair Y) (hZ : Fair Z) : Fair fun z => trio (X z) (Y z) (Z z) where
  smooth e := by
    obtain ⟨x, y, z, rfl⟩ := trio_surj e
    simp only [trio_inner]
    exact ((hX.smooth x).add (hY.smooth y)).add (hZ.smooth z)
  bounded η e0 := by
    obtain ⟨A, A0, hA⟩ := hX.bounded η e0
    obtain ⟨B, B0, hB⟩ := hY.bounded η e0
    obtain ⟨C, C0, hC⟩ := hZ.bounded η e0
    exact ⟨A + B + C, by positivity, fun z hz => (trio_bound _ _ _).trans (add_le_add (add_le_add (hA z hz) (hB z hz)) (hC z hz))⟩

theorem fair_zero : Fair fun _ => (0 : Space) := ⟨fun e => by simp only [inner_zero_right]; exact differentiableOn_const _, fun _ _ => ⟨0, le_rfl, fun _ _ => by rw [norm_zero]⟩⟩

theorem fair_neg {X : ℂ → Space} (h : Fair X) : Fair fun z => -X z :=
  ⟨fun e => by simp only [inner_neg_right]; exact (h.smooth e).neg, fun η e0 => by simpa only [norm_neg] using h.bounded η e0⟩

/-- A state together with what an instant sees of it. -/
noncomputable def sight (a : Bool) (u : Deep (1 / 2)) (w : ℝ) : Three := trio (into u.1) (into (feel a a w u)) (into (feel a (!a) w u))

theorem sight_add (a : Bool) (u v : Deep (1 / 2)) (w : ℝ) : sight a (u + v) w = sight a u w + sight a v w := by
  rw [sight, sight, sight, trio_add, feel_add, feel_add, map_add, map_add, show into (u + v).1 = into u.1 + into v.1 from map_add into u.1 v.1]

theorem sight_smul (a : Bool) (k : ℂ) (u : Deep (1 / 2)) (w : ℝ) : sight a (k • u) w = k • sight a u w := by
  rw [sight, sight, trio_smul, feel_smul, feel_smul, map_smul, map_smul, show into (k • u).1 = k • into u.1 from map_smul into k u.1]

theorem shape_squares (a : Bool) (u : Deep (1 / 2)) (w : ℝ) : shape w u a a = ‖feel a a w u‖ ^ 2 + ‖feel a (!a) w u‖ ^ 2 := by
  have n : ∀ v : Waves, ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := fun v => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  refine Complex.ofReal_injective ?_
  rw [← shape_real, Complex.ofReal_add, n, n, metric, Fintype.sum_bool]
  cases a
  · exact add_comm _ _
  · rfl

theorem sight_norm (a : Bool) (u : Deep (1 / 2)) (w : ℝ) : ‖sight a u w‖ ^ 2 = ‖u.1‖ ^ 2 + shape w u a a := by
  rw [sight, trio_norm, into.norm_map, into.norm_map, into.norm_map, shape_squares, add_assoc]

theorem sight_tame (a : Bool) (u : Deep (1 / 2)) : Continuous (sight a u) ∧ ∃ C, ∀ w, ‖sight a u w‖ ≤ C := by
  obtain ⟨c1, B, hB⟩ := feel_tame a a u
  obtain ⟨c2, C, hC⟩ := feel_tame a (!a) u
  refine ⟨trio_continuous continuous_const (into.continuous.comp c1) (into.continuous.comp c2), ‖u.1‖ + B + C, fun w => (trio_bound _ _ _).trans ?_⟩
  rw [into.norm_map, into.norm_map, into.norm_map]
  exact add_le_add (add_le_add le_rfl (hB w)) (hC w)

/-- What does not depend on the instant, and the two poles. -/
noncomputable def still (a : Bool) (z : ℂ) : Three := trio (lone a (!a) z) (lone a (!a) z) 0
noncomputable def upper (a : Bool) (z : ℂ) : Three := trio 0 (lone a (!a) z) (lone a a z)
noncomputable def under (a : Bool) (z : ℂ) : Three := trio 0 (-lone a (!a) z) (lone a a z)

theorem sight_lone (a : Bool) (w : ℝ) {z : ℂ} (h1 : 1 / 2 < z.re) (h : 1 < z.re) (m : create a (!a) ⟨z, h1⟩ empty ∈ Deep (1 / 2)) :
    sight a ⟨create a (!a) ⟨z, h1⟩ empty, m⟩ w = still a z + (2 * (z - pole w))⁻¹ • upper a z + (2 * (z - pole w + 2))⁻¹ • under a z := by
  have n1 : z + w * Complex.I - 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  have n2 : z + w * Complex.I + 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  have n3 : (z + w * Complex.I) ^ 2 - 1 ≠ 0 := by rw [show (z + w * Complex.I) ^ 2 - 1 = (z + w * Complex.I - 1) * (z + w * Complex.I + 1) by ring]; exact mul_ne_zero n1 n2
  have e1 : z - pole w = z + w * Complex.I - 1 := by rw [pole]; ring
  have e2 : z - pole w + 2 = z + w * Complex.I + 1 := by rw [pole]; ring
  rw [sight, feel_same a w h1 h m rfl, feel_other a w h1 h m rfl, map_smul, map_smul, still, upper, under, trio_smul, trio_smul, trio_add, trio_add, e2, e1, lone_eq _ _ h1, lone_eq _ _ h1]
  congr 1
  · simp
  · have c : (z + w * Complex.I) ^ 2 * ((z + w * Complex.I) ^ 2 - 1)⁻¹ = 1 + (2 * (z + w * Complex.I - 1))⁻¹ - (2 * (z + w * Complex.I + 1))⁻¹ := by
      field_simp
      ring
    rw [c]
    module
  · rw [zero_add, ← add_smul]
    congr 1
    field_simp
    ring

/-- **The mean value of the averaged geometry**: the entry `M^{aa}`, averaged over time with the weight `f`, in the state `u`. -/
noncomputable def share (f : ℝ → ℝ) (a : Bool) (u : Deep (1 / 2)) : ℝ := ∫ t, f t * shape t u a a

/-- The measure of the weight. -/
noncomputable def load (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (f t)

variable {f : ℝ → ℝ}

theorem load_finite (fi : Integrable f) : IsFiniteMeasure (load f) := isFiniteMeasure_withDensity_ofReal fi.2

theorem load_integral (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) (h : ℝ → ℝ) : ∫ t, h t ∂(load f) = ∫ t, f t * h t := by
  rw [load, integral_withDensity_eq_integral_toReal_smul₀ fi.aemeasurable.ennreal_ofReal (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [ENNReal.toReal_ofReal (f0 t), smul_eq_mul])

theorem shape_tame (a : Bool) (u : Deep (1 / 2)) : Continuous (fun t => shape t u a a) ∧ ∃ C, ∀ t, |shape t u a a| ≤ C := by
  obtain ⟨c1, B, hB⟩ := feel_tame a a u
  obtain ⟨c2, C, hC⟩ := feel_tame a (!a) u
  simp only [shape_squares]
  refine ⟨(c1.norm.pow 2).add (c2.norm.pow 2), B ^ 2 + C ^ 2, fun t => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hB t) 2) (pow_le_pow_left₀ (norm_nonneg _) (hC t) 2)

/-- The mean value exists for every weight that can be integrated. -/
theorem share_exists (fi : Integrable f) (a : Bool) (u : Deep (1 / 2)) : Integrable fun t => f t * shape t u a a := by
  obtain ⟨c, C, hC⟩ := shape_tame a u
  refine (fi.norm.mul_const C).mono' (fi.aestronglyMeasurable.mul c.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)

theorem share_nonneg (f0 : ∀ t, 0 ≤ f t) (a : Bool) (u : Deep (1 / 2)) : 0 ≤ share f a u :=
  integral_nonneg fun t => mul_nonneg (f0 t) (by show 0 ≤ shape t u a a; rw [shape_squares]; positivity)

theorem sight_total (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) (a : Bool) (u : Deep (1 / 2)) : ∫ t, ‖sight a u t‖ ^ 2 ∂(load f) = ‖u.1‖ ^ 2 * (∫ t, f t) + share f a u := by
  rw [load_integral fi f0, share, ← integral_const_mul, ← integral_add (fi.const_mul _) (share_exists fi a u)]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [sight_norm]; ring)

theorem square_length {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure ℝ} (x : Lp E 2 μ) : ‖x‖ ^ 2 = ∫ t, ‖x t‖ ^ 2 ∂μ := by
  refine Complex.ofReal_injective ?_
  have : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [this, L2.inner_def]
  refine Eq.trans ?_ integral_ofReal
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [inner_self_eq_norm_sq_to_K]; push_cast; rfl)

/-- The states with damped energies, together with what is seen of them. -/
def seenBy (f : ℝ → ℝ) (a : Bool) (R : ℝ) : Submodule ℂ (Lp Three 2 (load f)) where
  carrier := {x | ∃ u : Deep (1 / 2), u.1 ∈ Deep R ∧ x =ᵐ[load f] sight a u}
  zero_mem' := ⟨0, (Deep R).zero_mem, by
    filter_upwards [Lp.coeFn_zero Three 2 (load f)] with t ht
    have : sight a 0 t = 0 := by simpa using sight_smul a 0 0 t
    rw [ht, this]
    rfl⟩
  add_mem' := by
    rintro x y ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    refine ⟨u + v, (Deep R).add_mem hu hv, ?_⟩
    filter_upwards [Lp.coeFn_add x y, eu, ev] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, sight_add]
  smul_mem' := by
    rintro k x ⟨u, hu, eu⟩
    refine ⟨k • u, (Deep R).smul_mem k hu, ?_⟩
    filter_upwards [Lp.coeFn_smul k x, eu] with t h1 h2
    rw [h1, Pi.smul_apply, h2, sight_smul]

theorem upper_continuous (a : Bool) : Continuous fun t => upper a (pole t) := by
  have p : ∀ t, pole t ∈ far := fun t => show 1 / 2 < (pole t).re by rw [pole_re]; norm_num
  exact trio_continuous continuous_const ((lone_continuous a (!a)).comp_continuous pole_continuous p) ((lone_continuous a a).comp_continuous pole_continuous p)

theorem upper_length (a : Bool) (t : ℝ) : ‖upper a (pole t)‖ ^ 2 = 8 / 3 := by
  have p : 1 / 2 < (pole t).re := by rw [pole_re]; norm_num
  rw [upper, trio_norm, lone_length _ _ p, lone_length _ _ p, pole_re, norm_zero]
  cases a <;> norm_num

theorem upper_mem [IsFiniteMeasure (load f)] (a : Bool) : MemLp (fun t => upper a (pole t)) 2 (load f) := by
  refine MemLp.of_bound (upper_continuous a).aestronglyMeasurable 2 (Eventually.of_forall fun t => ?_)
  have := upper_length a t
  nlinarith [norm_nonneg (upper a (pole t))]

theorem sight_mem [IsFiniteMeasure (load f)] (a : Bool) (u : Deep (1 / 2)) : MemLp (sight a u) 2 (load f) := by
  obtain ⟨c, C, hC⟩ := sight_tame a u
  exact MemLp.of_bound c.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **What is left over can be reached**: the residue at the pole is a limit of states that are seen, although no state belongs to it. -/
theorem reached (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) {p q : ℝ} (pq : p < q) (fz : ∀ t ∈ Ioo p q, f t = 0) (a : Bool) (R : ℝ) [IsFiniteMeasure (load f)] :
    (upper_mem (f := f) a).toLp ∈ (seenBy f a R).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro G hG
  rw [Submodule.mem_orthogonal'] at hG
  have m : AEStronglyMeasurable G (load f) := Lp.aestronglyMeasurable G
  have i : Integrable (fun t => ‖G t‖) (load f) := ((Lp.memLp G).integrable one_le_two).norm
  have b := blind (μ := load f) (G := G) fi f0 pq fz rfl m i (P := still a) (A := upper a) (D := under a)
    (fair_trio (lone_fair _ _) (lone_fair _ _) fair_zero) (fair_trio fair_zero (lone_fair _ _) (lone_fair _ _)) (fair_trio fair_zero (fair_neg (lone_fair _ _)) (lone_fair _ _))
    (upper_continuous a) (R := |R| + 1) fun z hz => by
      have h1 : 1 / 2 < z.re := by linarith [abs_nonneg R]
      have h2 : 1 < z.re := by linarith [abs_nonneg R]
      have d := lone_deep a (!a) (1 / 2) z (by rw [half]; linarith)
      have w := hG (sight_mem a ⟨_, d⟩).toLp ⟨⟨_, d⟩, lone_deep a (!a) R z (by linarith), MemLp.coeFn_toLp _⟩
      rw [L2.inner_def] at w
      rw [← w]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (sight_mem (f := f) a ⟨_, d⟩)] with t ht
      rw [ht, sight_lone a t h1 h2 d]
  rw [L2.inner_def, ← b]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (upper_mem (f := f) a)] with t ht
  rw [ht]

/-- **The mean values of a sharply cut average do not close.** Let the weight `f` be positive or zero, not zero altogether, and let it vanish on some stretch of time. Then there are states whose lengths go to zero and whose averages settle, but the averages go to `8/3` of the whole weight and not to zero. The states can be taken from those whose high energies are damped as much as one likes. -/
theorem torn (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) {p q : ℝ} (pq : p < q) (fz : ∀ t ∈ Ioo p q, f t = 0) (some : 0 < ∫ t, f t) (a : Bool) (R : ℝ) :
    ∃ ψ : ℕ → Deep (1 / 2), (∀ n, (ψ n).1 ∈ Deep R) ∧ Tendsto (fun n => ‖(ψ n).1‖) atTop (𝓝 0) ∧ (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, share f a (ψ n - ψ m) < ε)
      ∧ Tendsto (fun n => share f a (ψ n)) atTop (𝓝 (8 / 3 * ∫ t, f t)) := by
  haveI := load_finite fi
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.mp (reached fi f0 pq fz a R)
  choose ψ deep eq using hx
  let Y := (upper_mem (f := f) a).toLp
  have len : ∀ n, ‖x n‖ ^ 2 = ‖(ψ n).1‖ ^ 2 * (∫ t, f t) + share f a (ψ n) := fun n => by
    rw [square_length, ← sight_total fi f0]
    exact integral_congr_ae ((eq n).mono fun t ht => by simp only [ht])
  have lenY : ‖Y‖ ^ 2 = 8 / 3 * ∫ t, f t := by
    rw [square_length, ← integral_const_mul]
    rw [integral_congr_ae ((MemLp.coeFn_toLp (upper_mem (f := f) a)).mono fun t ht => by show ‖Y t‖ ^ 2 = 8 / 3; rw [show Y t = _ from ht, upper_length] : _ =ᵐ[load f] fun _ => (8 / 3 : ℝ)), load_integral fi f0]
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  have first : ∀ n, ‖(ψ n).1‖ ^ 2 * ∫ t, f t ≤ ‖x n - Y‖ ^ 2 := fun n => by
    have c : ‖(ψ n).1‖ ^ 2 * ∫ t, f t = ∫ _, ‖(ψ n).1‖ ^ 2 ∂(load f) := by
      rw [load_integral fi f0, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    rw [c, square_length]
    refine integral_mono_ae (integrable_const _) ((Lp.memLp (x n - Y)).norm.integrable_sq) ?_
    filter_upwards [Lp.coeFn_sub (x n) Y, eq n, MemLp.coeFn_toLp (upper_mem (f := f) a)] with t h1 h2 h3
    have e : (x n - Y : Lp Three 2 (load f)) t = sight a (ψ n) t + (-1 : ℂ) • upper a (pole t) := by
      rw [h1, Pi.sub_apply, h2, show (Y : ℝ → Three) t = _ from h3, neg_one_smul, sub_eq_add_neg]
    show ‖(ψ n).1‖ ^ 2 ≤ ‖(x n - Y : Lp Three 2 (load f)) t‖ ^ 2
    rw [e, sight, upper, trio_smul, trio_add, trio_norm, smul_zero, add_zero, into.norm_map, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have away : Tendsto (fun n => ‖x n - Y‖ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp lim).pow 2
    simpa using this
  have small : Tendsto (fun n => ‖(ψ n).1‖ ^ 2 * ∫ t, f t) atTop (𝓝 0) := squeeze_zero (fun n => by positivity) first away
  refine ⟨ψ, deep, ?_, fun ε e0 => ?_, ?_⟩
  · have := (small.div_const (∫ t, f t)).sqrt
    simpa [mul_div_assoc, div_self some.ne'] using this
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.mpr e0)
    refine ⟨N, fun n hn m hm => ?_⟩
    have d := hN n hn m hm
    rw [dist_eq_norm] at d
    have sq : ‖x n - x m‖ ^ 2 < ε := by
      calc ‖x n - x m‖ ^ 2 < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ d (norm_nonneg _) two_ne_zero
        _ = ε := Real.sq_sqrt e0.le
    have l : ‖x n - x m‖ ^ 2 = ‖(ψ n - ψ m).1‖ ^ 2 * (∫ t, f t) + share f a (ψ n - ψ m) := by
      rw [square_length, ← sight_total fi f0]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (x n) (x m), eq n, eq m] with t h1 h2 h3
      have s : ψ n - ψ m = ψ n + (-1 : ℂ) • ψ m := by rw [neg_one_smul, sub_eq_add_neg]
      rw [h1, Pi.sub_apply, h2, h3, s, sight_add, sight_smul, neg_one_smul, sub_eq_add_neg]
    have : 0 ≤ ‖(ψ n - ψ m).1‖ ^ 2 * ∫ t, f t := by positivity
    linarith
  · have t := ((lim.norm.pow 2).sub small)
    rw [show ‖(upper_mem (f := f) a).toLp‖ ^ 2 = 8 / 3 * ∫ t, f t from lenY, sub_zero] at t
    refine t.congr fun n => ?_
    rw [len]
    ring

#print axioms seen
#print axioms feel_tame
#print axioms trio_inner
#print axioms trio_norm
#print axioms trio_surj
#print axioms trio_add
#print axioms trio_smul
#print axioms trio_continuous
#print axioms trio_bound
#print axioms fair_trio
#print axioms fair_zero
#print axioms fair_neg
#print axioms sight_add
#print axioms sight_smul
#print axioms shape_squares
#print axioms sight_norm
#print axioms sight_tame
#print axioms sight_lone
#print axioms load_finite
#print axioms load_integral
#print axioms shape_tame
#print axioms share_exists
#print axioms share_nonneg
#print axioms sight_total
#print axioms square_length
#print axioms upper_continuous
#print axioms upper_length
#print axioms upper_mem
#print axioms sight_mem
#print axioms reached
#print axioms torn
end Torn
