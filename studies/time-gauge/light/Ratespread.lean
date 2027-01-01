import Tamerules
import Ownpace

/- **What a wrong rate costs, exactly.** Let the light run with other rates `f'` than those that stand in the equation without time. In the state each pattern of quanta has the difference of its two energies, `energy (f' - f)`. `spread` says how far this difference is from being one sharp number `c`. **The rests of Schrödinger's equation along the two courses differ by exactly this spread**, at every light by the vector `seen (counted ..)` (`rests_point`). So if the matter follows Schrödinger's equation along both courses, with the rests `g` and `δ`, the spread is at most `g + δ` for some `c` (`rests_apart`). And along any course there is a rest of at most `g` and the spread (`rest_from`). The state fixes the rates of its light as far as the numbers of quanta in it are uncertain, and no further. -/
namespace Ratespread
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open OneTime (turn turn_norm turn_add)
open Waveclocks (energy energy_add)
open Portrait (area)
open Askall (amp)
open Asklight (push seen rest acts seen_sum seen_norm amp_adds acts_seen rest_norm rest_le)
open Lightclock (Timeless turned turned_zero turned_add turned_keeps push_sym slopes_add products acts_adds amp_turned)
open Pairsums Lightforce Courses Ownpace

section squares
variable {Ω W : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem size_l2 {u : Ω → W} (hu : MemLp u 2 μ) : √(∫ z, ‖u z‖ ^ 2 ∂μ) = ‖hu.toLp u‖ := by
  rw [Real.sqrt_eq_iff_mul_self_eq (integral_nonneg fun _ => sq_nonneg _) (norm_nonneg _), ← sq, ← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with z hz
  rw [hz, inner_self_eq_norm_sq]

/-- The mean squares of two functions and of their difference. -/
theorem apart_l2 {a b : Ω → W} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) {g δ : ℝ} (g0 : 0 ≤ g) (δ0 : 0 ≤ δ) (la : ∫ z, ‖a z‖ ^ 2 ∂μ ≤ g ^ 2) (lb : ∫ z, ‖b z‖ ^ 2 ∂μ ≤ δ ^ 2) : √(∫ z, ‖a z - b z‖ ^ 2 ∂μ) ≤ g + δ := by
  have e := size_l2 (ha.sub hb)
  rw [MemLp.toLp_sub ha hb] at e
  refine (le_of_eq e).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · rw [← size_l2 ha]; exact Real.sqrt_le_iff.mpr ⟨g0, la⟩
  · rw [← size_l2 hb]; exact Real.sqrt_le_iff.mpr ⟨δ0, lb⟩

end squares

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Φ : (κ →₀ ℕ) → W}

/-- The quanta are counted with the weights `w`, and `c` is taken off. -/
noncomputable def counted (w : κ → ℝ) (c : ℝ) (Φ : (κ →₀ ℕ) → W) : (κ →₀ ℕ) → W := fun n => ((energy w n - c : ℝ) : ℂ) • Φ n

/-- **How far the weighted number of quanta is from the sharp value `c`** in the state `Φ`: the root of the mean square of the difference. -/
noncomputable def spread (w : κ → ℝ) (c : ℝ) (Φ : (κ →₀ ℕ) → W) : ℝ := len (counted w c Φ)

theorem counted_tame (t : Tame Φ) (w : κ → ℝ) (c : ℝ) : Tame (counted w c Φ) := by
  have e : counted w c Φ = (fun n => (energy w n : ℂ) • Φ n) + (-(c : ℂ)) • Φ := funext fun n => by
    show ((energy w n - c : ℝ) : ℂ) • Φ n = (energy w n : ℂ) • Φ n + (-(c : ℂ)) • Φ n
    push_cast
    module
  rw [e]
  exact (Tamerules.weighed w t).add (t.smul _)

omit [Fintype κ] in
theorem spread_sq (w : κ → ℝ) (c : ℝ) (Φ : (κ →₀ ℕ) → W) : spread w c Φ ^ 2 = ∑' n, (energy w n - c) ^ 2 * ‖Φ n‖ ^ 2 := by
  rw [spread, len_sq]
  exact tsum_congr fun n => by rw [counted, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

variable [CompleteSpace W] {f f' : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **How the state that is found changes at the first moment**, if the light runs with the rates `f`. -/
theorem goes_on (t : Tame Φ) (f : κ → ℝ) (E : ℝ) (z : κ → ℂ) : HasDerivAt (along (turned f) (seen Φ) E z) (Complex.I • seen (counted f E Φ) z) 0 := by
  have ct := counted_tame t f E
  have phase : ∀ n s, turn (-E * s) * amp n (turned f s z) = amp n z * turn ((energy f n - E) * s) := fun n s => by
    rw [amp_turned, show (energy f n - E) * s = energy f n * s + -E * s by ring, turn_add]
    ring
  have whole : ∀ s, HasSum (fun n => amp n z • turn ((energy f n - E) * s) • Φ n) (along (turned f) (seen Φ) E z s) := fun s => by
    refine ((seen_sum t.sq (turned f s z)).const_smul (turn (-E * s))).congr_fun fun n => ?_
    rw [smul_smul, smul_smul, phase]
  have d := slopes_add (products (amp_adds z) ct.sq (fun _ => norm_nonneg _) fun _ => norm_nonneg _) (G := fun n s => amp n z • turn ((energy f n - E) * s) • Φ n) (G' := fun n s => amp n z • (Complex.I * (energy f n - E : ℝ) * turn ((energy f n - E) * s)) • Φ n)
    (fun n s => ((Anyroom.turn_moves (energy f n - E) s).smul_const (Φ n)).const_smul (amp n z)) (fun n s => by
      rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_I, turn_norm, one_mul, mul_one, counted, norm_smul]) (fun s => (whole s).summable) 0
  have e : ∑' n, amp n z • (Complex.I * (energy f n - E : ℝ) * turn ((energy f n - E) * 0)) • Φ n = Complex.I • seen (counted f E Φ) z := by
    refine (((seen_sum ct.sq z).const_smul Complex.I).congr_fun fun n => ?_).tsum_eq
    rw [mul_zero, show turn 0 = 1 by simp [turn], mul_one, counted, smul_comm Complex.I (amp n z), smul_smul Complex.I]
  rw [e] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun s => (whole s).tsum_eq.symm)

omit [CompleteSpace W] in
/-- To read a movement that begins at zero in another way that is continuous in time does not change its first rate. -/
theorem read_on (cont : ∀ w, Continuous fun t => R t w) {u : ℝ → W} {D : W} (u0 : u 0 = 0) (d : HasDerivAt u D 0) : HasDerivAt (fun t => R t (u t)) (R 0 D) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  have a : Tendsto (fun t => R t D) (𝓝[≠] 0) (𝓝 (R 0 D)) := ((cont D).tendsto 0).mono_left nhdsWithin_le_nhds
  have b : Tendsto (fun t => R t (slope u 0 t) - R t D) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => le_of_eq ?_) (tendsto_iff_norm_sub_tendsto_zero.mp d)
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have c := b.add a
  rw [zero_add] at c
  refine c.congr fun t => ?_
  simp only [sub_add_cancel, slope_def_module, u0, map_zero, sub_zero]
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem energy_minus (f f' : κ → ℝ) (n : κ →₀ ℕ) : energy (fun k => f' k - f k) n = energy f' n - energy f n := by
  rw [energy, energy, energy, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **At every light the two rests differ by what the count of quanta gives.** The same state obeys Schrödinger's equation with the same force along the course with the rates `f`, up to the rest `r`, and along the course with the rates `f'`, up to the rest `r'`. -/
theorem rests_point (cont : ∀ w, Continuous fun t => R t w) (t : Tame Φ) {F : (κ → ℂ) → W →L[ℂ] W} {r r' : (κ → ℂ) → W} {E E' g δ : ℝ} (C : Course (area κ) (turned f) R F (seen Φ) r E g) (C' : Course (area κ) (turned f') R F (seen Φ) r' E' δ) (z : κ → ℂ) :
    seen (counted (fun k => f' k - f k) (E' - E) Φ) z = r z - r' z := by
  have zero : ∀ (f : κ → ℝ) (E : ℝ), along (turned f) (seen Φ) E z 0 = seen Φ z := fun f E => by rw [along, turned_zero, mul_zero]; simp [turn]
  have d := (C'.moves z 0).sub (C.moves z 0)
  have on := read_on cont (u := fun t => (R t).symm (along (turned f') (seen Φ) E' z t) - (R t).symm (along (turned f) (seen Φ) E z t)) (by simp only [zero, sub_self]) d
  have same : (fun t => R t ((R t).symm (along (turned f') (seen Φ) E' z t) - (R t).symm (along (turned f) (seen Φ) E z t))) = fun t => along (turned f') (seen Φ) E' z t - along (turned f) (seen Φ) E z t := funext fun t => by
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [same] at on
  have k := on.unique ((goes_on t f' E' z).sub (goes_on t f E z))
  simp only [zero, C.start, C'.start, mul_zero, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply] at k
  have o : turn 0 = 1 := by simp [turn]
  rw [o, one_smul, one_smul] at k
  have s : seen (counted (fun k => f' k - f k) (E' - E) Φ) z = seen (counted f' E' Φ) z - seen (counted f E Φ) z := by
    refine (seen_sum (counted_tame t _ _).sq z).unique (((seen_sum (counted_tame t f' E').sq z).sub (seen_sum (counted_tame t f E).sq z)).congr_fun fun n => ?_)
    rw [← smul_sub, counted, counted, counted, energy_minus, ← sub_smul]
    congr 2
    push_cast
    ring
  rw [s]
  refine smul_right_injective W Complex.I_ne_zero ?_
  show Complex.I • (seen (counted f' E' Φ) z - seen (counted f E Φ) z) = Complex.I • (r z - r' z)
  rw [smul_sub Complex.I (seen (counted f' E' Φ) z), ← k]
  module

variable [DecidableEq κ]

/-- **Two courses, one state.** If the matter follows Schrödinger's equation along both courses with rests of at most `g` and `δ`, then the quanta, counted with the differences of the rates, are sharp up to `g + δ`. -/
theorem rests_apart (cont : ∀ w, Continuous fun t => R t w) (t : Tame Φ) {d : W →L[ℂ] W} {r : κ → ℝ} {g δ : ℝ} (g0 : 0 ≤ g) (δ0 : 0 ≤ δ) (F : Follows f R d r Φ g) (F' : Follows f' R d r Φ δ) : ∃ c, spread (fun k => f' k - f k) c Φ ≤ g + δ := by
  obtain ⟨a, E, C⟩ := F
  obtain ⟨b, E', C'⟩ := F'
  refine ⟨E' - E, ?_⟩
  have k := apart_l2 C.small C'.small g0 δ0 C.rest C'.rest
  have e := (seen_norm (counted_tame t (fun k => f' k - f k) (E' - E)).sq).2
  simp only [rests_point cont t C C'] at e
  rwa [e] at k

/-- **Any rates.** `Φ` solves the equation without time with the rates `f`. Let the light run with any rates `f'`, and take any number `c`. Then the matter follows Schrödinger's equation in this light with a rest of at most `g` and the spread. With `rests_apart` this says: the smallest rest for the rates `f'` lies between the smallest spread minus `g` and the smallest spread plus `g`. -/
theorem rest_from (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (t : Tame Φ) {A : κ → W →L[ℂ] W} {E g : ℝ} (g0 : 0 ≤ g) (h : Timeless f R A E Φ) (hg : ∑ k, ‖A k‖ ^ 2 ≤ g ^ 2) (f' : κ → ℝ) (c : ℝ) :
    Course (area κ) (turned f') R (push A) (seen Φ) (fun z => rest A Φ z - seen (counted (fun k => f' k - f k) c Φ) z) (E + c) (g + spread (fun k => f' k - f k) c Φ) := by
  set w : κ → ℝ := fun k => f' k - f k with hw
  have ct := counted_tame t w c
  have rn := rest_norm A one.summable
  have rl : ∫ z, ‖rest A Φ z‖ ^ 2 ∂(area κ) ≤ g ^ 2 := (rest_le A one.summable).trans (by rw [one.tsum_eq, mul_one]; exact hg)
  have sn := seen_norm ct.sq
  have s0 : 0 ≤ spread w c Φ := len_nonneg _
  have small := apart_l2 rn.1 sn.1 g0 s0 rl (by rw [sn.2, spread, len_sq])
  refine ⟨turned_keeps f', turned_zero f', turned_add f', push_sym A, (seen_norm one.summable).1, (seen_norm one.summable).2.trans one.tsum_eq, rn.1.sub sn.1, (Real.sqrt_le_iff.mp small).2, fun z s => ?_⟩
  have phase : ∀ n s, turn (-(E + c) * s) * amp n (turned f' s z) = amp n z * turn ((energy f' n - (E + c)) * s) := fun n s => by
    rw [amp_turned, show (energy f' n - (E + c)) * s = energy f' n * s + -(E + c) * s by ring, turn_add]
    ring
  have total : ∀ s, HasSum (fun n => amp n z • turn ((energy f' n - (E + c)) * s) • (R s).symm (Φ n)) ((R s).symm (along (turned f') (seen Φ) (E + c) z s)) := fun s => by
    have a := ((seen_sum one.summable (turned f' s z)).const_smul (turn (-(E + c) * s))).mapL ((R s).symm.toContinuousLinearEquiv : W →L[ℂ] W)
    refine a.congr_fun fun n => ?_
    show _ = (R s).symm (turn (-(E + c) * s) • amp n (turned f' s z) • Φ n)
    rw [smul_smul (turn (-(E + c) * s)), phase, map_smul, ← smul_smul]
  have force : HasSum (fun n => amp n z • (-Complex.I • turn ((energy f' n - (E + c)) * s) • (R s).symm (acts A Φ n - counted w c Φ n))) (-Complex.I • (R s).symm (push A (turned f' s z) (along (turned f') (seen Φ) (E + c) z s) + turn (-(E + c) * s) • (rest A Φ (turned f' s z) - seen (counted w c Φ) (turned f' s z)))) := by
    have a := ((((acts_seen A one.summable (turned f' s z)).sub (seen_sum ct.sq (turned f' s z))).const_smul (turn (-(E + c) * s))).mapL ((R s).symm.toContinuousLinearEquiv : W →L[ℂ] W)).const_smul (-Complex.I)
    have e : -Complex.I • ((R s).symm.toContinuousLinearEquiv : W →L[ℂ] W) (turn (-(E + c) * s) • (push A (turned f' s z) (seen Φ (turned f' s z)) + rest A Φ (turned f' s z) - seen (counted w c Φ) (turned f' s z))) = -Complex.I • (R s).symm (push A (turned f' s z) (along (turned f') (seen Φ) (E + c) z s) + turn (-(E + c) * s) • (rest A Φ (turned f' s z) - seen (counted w c Φ) (turned f' s z))) := by
      rw [along, map_smul (push A _), ← smul_add, add_sub_assoc]
      rfl
    rw [← e]
    refine a.congr_fun fun n => ?_
    show _ = -Complex.I • (R s).symm (turn (-(E + c) * s) • (amp n (turned f' s z) • acts A Φ n - amp n (turned f' s z) • counted w c Φ n))
    rw [← smul_sub, smul_smul (turn (-(E + c) * s)), phase, map_smul, ← smul_smul, smul_comm (amp n z)]
  have bound : Summable fun n => ‖amp n z‖ * (‖acts A Φ n‖ + ‖counted w c Φ n‖) := ((acts_adds A one.summable z).add (products (amp_adds z) ct.sq (fun _ => norm_nonneg _) fun _ => norm_nonneg _)).congr fun n => by ring
  have d := slopes_add bound (G := fun n s => amp n z • turn ((energy f' n - (E + c)) * s) • (R s).symm (Φ n)) (G' := fun n s => amp n z • (-Complex.I • turn ((energy f' n - (E + c)) * s) • (R s).symm (acts A Φ n - counted w c Φ n)))
    (fun n s => by
      refine HasDerivAt.const_smul (amp n z) ?_
      have p := (Anyroom.turn_moves (energy w n - c) s).smul (h n s)
      have join : ∀ s, turn ((energy w n - c) * s) * turn ((energy f n - E) * s) = turn ((energy f' n - (E + c)) * s) := fun s => by
        rw [← turn_add, hw, energy_minus]
        congr 1
        ring
      have fn : (fun s => turn ((energy f' n - (E + c)) * s) • (R s).symm (Φ n)) = fun s => turn ((energy w n - c) * s) • turn ((energy f n - E) * s) • (R s).symm (Φ n) := funext fun s => by rw [smul_smul, join]
      rw [fn]
      refine p.congr_deriv ?_
      rw [← join s, counted, map_sub, map_smul]
      module) (fun n s => by
        rw [norm_smul, norm_smul, norm_smul, norm_neg, Complex.norm_I, turn_norm, one_mul, one_mul, LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)) (fun s => (total s).summable) s
  rw [force.tsum_eq] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun s => (total s).tsum_eq.symm)

#print axioms size_l2
#print axioms apart_l2
#print axioms counted_tame
#print axioms spread_sq
#print axioms goes_on
#print axioms read_on
#print axioms energy_minus
#print axioms rests_point
#print axioms rests_apart
#print axioms rest_from
end Ratespread
