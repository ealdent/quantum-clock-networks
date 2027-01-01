import Truelight
import Onlywaves
import Solve

/- **The laws exist.** The theorems about matter in light assume a law of light and matter together, and they speak about every law of the matter in a classical wave. Here all these laws are constructed. Take any law that is continuous in time, and add a bounded energy that may depend on time. Then there is exactly one law with this additional energy (`exists_law`, `one_law`). If nothing depends on time, the new law does not depend on time either (`steady`). This gives the law of light and matter together (`light_law`, `true_law`) and the law of the matter in every classical wave (`wave_law`). At the end there is an atom that shares its energy with one wave: nothing ever changes, and the energy between atom and wave is not zero (`atom`, `real_atom`). -/
namespace Lawstands
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap

section law
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {K : ℝ → V →L[ℂ] V}

/-- A path `y` obeys the equation of the law with the additional energy `K t`, seen from the law `U₀`. -/
def Goes (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (K : ℝ → V →L[ℂ] V) (y : ℝ → V) : Prop := ∀ t, HasDerivAt y (-Complex.I • (U₀ t).symm (K t (U₀ t (y t)))) t

/-- If a law is continuous in time, so is the way back. -/
theorem back_cont (cont : ∀ x, Continuous fun t => U₀ t x) (x : V) : Continuous fun t => (U₀ t).symm x := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_iff_norm_sub_tendsto_zero.mp ((cont ((U₀ t).symm x)).tendsto t)).congr fun s => ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.norm_map (U₀ s) ((U₀ s).symm x - _), map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]

/-- The sum of two paths that obey the equation obeys it. -/
theorem Goes.add {y z : ℝ → V} (hy : Goes U₀ K y) (hz : Goes U₀ K z) : Goes U₀ K fun t => y t + z t := fun t => by
  simpa only [map_add, smul_add] using (hy t).add (hz t)

/-- A multiple of a path that obeys the equation obeys it. -/
theorem Goes.smul {y : ℝ → V} (hy : Goes U₀ K y) (c : ℂ) : Goes U₀ K fun t => c • y t := fun t => by
  refine ((hy t).const_smul c).congr_deriv ?_
  rw [map_smul, map_smul, map_smul, smul_comm]

variable [CompleteSpace V]

/-- The additional energy, seen from the law `U₀`, is continuous in time on every state. -/
theorem seen_cont (cont : ∀ x, Continuous fun t => U₀ t x) (contK : ∀ x, Continuous fun t => K t x) (x : V) : Continuous fun t => (U₀ t).symm (K t (U₀ t x)) := by
  have a : Continuous fun t => K t (U₀ t x) := Solve.along (A := fun t => (K t).restrictScalars ℝ) contK (cont x)
  exact Solve.along (A := fun t => (((U₀ t).symm.toContinuousLinearEquiv : V →L[ℂ] V)).restrictScalars ℝ) (back_cont cont) a

/-- For each state and each time there is a path through this state that obeys the equation. -/
theorem goes_at (cont : ∀ x, Continuous fun t => U₀ t x) (contK : ∀ x, Continuous fun t => K t x) (a : ℝ) (x : V) : ∃ y, y a = x ∧ Goes U₀ K y :=
  Solve.exists_at (A := fun t => (-Complex.I • (((U₀ t).symm.toContinuousLinearEquiv : V →L[ℂ] V) * K t * ((U₀ t).toContinuousLinearEquiv : V →L[ℂ] V))).restrictScalars ℝ) (fun x => (seen_cont cont contK x).const_smul (-Complex.I)) a x

/-- Two paths that obey the equation keep their inner product. -/
theorem Goes.kept (sym : ∀ t, adjoint (K t) = K t) {y z : ℝ → V} (hy : Goes U₀ K y) (hz : Goes U₀ K z) (s t : ℝ) : ⟪y s, z s⟫_ℂ = ⟪y t, z t⟫_ℂ := by
  have d : ∀ t, HasDerivAt (fun t => ⟪y t, z t⟫_ℂ) 0 t := fun t => by
    refine ((hy t).inner ℂ (hz t)).congr_deriv ?_
    have e1 : ⟪y t, (U₀ t).symm (K t (U₀ t (z t)))⟫_ℂ = ⟪U₀ t (y t), K t (U₀ t (z t))⟫_ℂ := by
      rw [← LinearIsometryEquiv.inner_map_map (U₀ t), LinearIsometryEquiv.apply_symm_apply]
    have e2 : ⟪(U₀ t).symm (K t (U₀ t (y t))), z t⟫_ℂ = ⟪U₀ t (y t), K t (U₀ t (z t))⟫_ℂ := by
      rw [← LinearIsometryEquiv.inner_map_map (U₀ t), LinearIsometryEquiv.apply_symm_apply, ← adjoint_inner_right, sym]
    rw [inner_smul_right, inner_smul_left, e1, e2, map_neg, Complex.conj_I]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s t

/-- Two paths that obey the equation and meet once are the same. -/
theorem Goes.meet (sym : ∀ t, adjoint (K t) = K t) {y z : ℝ → V} (hy : Goes U₀ K y) (hz : Goes U₀ K z) {a : ℝ} (h : y a = z a) (t : ℝ) : y t = z t := by
  have k := (hy.add (hz.smul (-1))).kept sym (hy.add (hz.smul (-1))) t a
  simp only [h, neg_smul, one_smul, add_neg_cancel, inner_zero_left] at k
  exact add_neg_eq_zero.mp (inner_self_eq_zero.mp k)

/-- **The law exists.** Let `U₀` be any law that is continuous in time on every state. Add the energy `K t`. It is bounded at each time, it may depend on time, and it is continuous in time on every state. Then there is a law with this additional energy. No common bound for all times is needed. -/
theorem exists_law (cont : ∀ x, Continuous fun t => U₀ t x) (sym : ∀ t, adjoint (K t) = K t) (contK : ∀ x, Continuous fun t => K t x) : ∃ M : ℝ → V ≃ₗᵢ[ℂ] V, Evolves U₀ M K := by
  choose y y0 hy using goes_at cont contK 0
  let L : ℝ → V →ₗᵢ[ℂ] V := fun t =>
    { toFun := fun x => y x t
      map_add' := fun x z => (hy (x + z)).meet sym ((hy x).add (hy z)) (a := 0) (by simp only [y0]) t
      map_smul' := fun c x => (hy (c • x)).meet sym ((hy x).smul c) (a := 0) (by simp only [y0]) t
      norm_map' := fun x => by
        have k := (hy x).kept sym (hy x) t 0
        rw [y0, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast k) }
  have onto : ∀ t, Function.Surjective (L t) := fun t v => by
    obtain ⟨z, zt, hz⟩ := goes_at cont contK t v
    exact ⟨z 0, ((hy (z 0)).meet sym hz (y0 _) t).trans zt⟩
  refine ⟨fun t => (LinearIsometryEquiv.ofSurjective (L t) (onto t)).trans (U₀ t), sym, fun x => congrArg (U₀ 0) (y0 x), fun x t => ?_⟩
  have e : (fun t => (U₀ t).symm (((LinearIsometryEquiv.ofSurjective (L t) (onto t)).trans (U₀ t)) x)) = y x := funext fun t => (U₀ t).symm_apply_apply _
  rw [e]
  exact hy x t

variable {M M' : ℝ → V ≃ₗᵢ[ℂ] V}

/-- What a law does with a state, seen from `U₀`, obeys the equation. -/
theorem goes_of (h : Evolves U₀ M K) (x : V) : Goes U₀ K fun t => (U₀ t).symm (M t x) := fun t => by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.moves x t

/-- **There is only one such law.** -/
theorem one_law (h : Evolves U₀ M K) (h' : Evolves U₀ M' K) : M = M' := funext fun t => LinearIsometryEquiv.ext fun x => by
  have e := (goes_of h x).meet h.sym (goes_of h' x) (a := 0) (by rw [h.start, h'.start]) t
  exact (U₀ t).symm.injective e

/-- The new law is continuous in time as well. -/
theorem law_cont (cont : ∀ x, Continuous fun t => U₀ t x) (h : Evolves U₀ M K) (x : V) : Continuous fun t => M t x := by
  have c : Continuous fun t => (U₀ t).symm (M t x) := continuous_iff_continuousAt.mpr fun t => (h.moves x t).continuousAt
  have := Solve.along (A := fun t => ((U₀ t).toContinuousLinearEquiv : V →L[ℂ] V).restrictScalars ℝ) cont c
  exact this.congr fun t => (U₀ t).apply_symm_apply _

/-- **The new law does not depend on time.** If `U₀` does the same at every time, and the additional energy `H` is always the same, then the new law does the same at every time: to wait `t` and then `s` is to wait `s + t`. -/
theorem steady {H : V →L[ℂ] V} (group : ∀ s t x, U₀ (s + t) x = U₀ s (U₀ t x)) (h : Evolves U₀ M fun _ => H) (s t : ℝ) (x : V) : M (s + t) x = M s (M t x) := by
  have back : ∀ s z, (U₀ s).symm z = U₀ t ((U₀ (s + t)).symm z) := fun s z => by
    rw [Onlywaves.back_eq, ← group, LinearIsometryEquiv.apply_symm_apply]
  have zero : ∀ z, U₀ 0 z = z := fun z => (U₀ 0).injective (by rw [← group, add_zero])
  have p := Onlywaves.path h (y := fun s => (U₀ s).symm (M (s + t) x)) (x := M t x) (by show (U₀ 0).symm (M (0 + t) x) = _; rw [zero_add, Onlywaves.back_eq, zero]) (fun s => by
    have d := (h.moves x (s + t)).comp_add_const s t
    have d' := (((U₀ t).toContinuousLinearEquiv : V →L[ℂ] V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s d
    have e : (fun s => (U₀ s).symm (M (s + t) x)) = fun s => U₀ t ((U₀ (s + t)).symm (M (s + t) x)) := funext fun s => back s _
    rw [LinearIsometryEquiv.apply_symm_apply, back s, e, ← map_smul]
    exact d') s
  rw [p, LinearIsometryEquiv.apply_symm_apply]

/-- **An additional energy that is always the same.** The new law exists and is continuous in time. If `U₀` does the same at every time, so does the new law. -/
theorem fixed_law (cont : ∀ x, Continuous fun t => U₀ t x) {H : V →L[ℂ] V} (sym : adjoint H = H) :
    ∃ M : ℝ → V ≃ₗᵢ[ℂ] V, (Evolves U₀ M fun _ => H) ∧ (∀ x, Continuous fun t => M t x) ∧ ((∀ s t x, U₀ (s + t) x = U₀ s (U₀ t x)) → ∀ s t x, M (s + t) x = M s (M t x)) := by
  obtain ⟨M, h⟩ := exists_law cont (fun _ => sym) fun _ => continuous_const
  exact ⟨M, h, law_cont cont h, fun group => steady group h⟩

/-- **A state with a sharp additional energy only turns.** If the additional energy `H` has the sharp value `c` in the state `Φ`, and the law `U₀` only turns `Φ`, then the new law only turns `Φ`. -/
theorem sharp_rests {H : V →L[ℂ] V} (h : Evolves U₀ M fun _ => H) {c : ℝ} {Φ : V} (sharp : H Φ = (c : ℂ) • Φ) {p : ℝ → ℂ} (rest : ∀ t, U₀ t Φ = p t • Φ) (t : ℝ) : M t Φ = (turn (-c * t) * p t) • Φ := by
  have q := Onlywaves.path h (y := fun t => turn (-c * t) • Φ) (x := Φ) (by simp [turn]) (fun t => by
    refine ((Anyroom.turn_moves (-c) t).smul_const Φ).congr_deriv ?_
    have e : (U₀ t).symm (H (U₀ t (turn (-c * t) • Φ))) = (turn (-c * t) * c) • Φ := by
      rw [Onlywaves.back_eq, map_smul, map_smul, map_smul, rest, map_smul, sharp, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    rw [e, smul_smul]
    congr 1
    push_cast
    ring) t
  rw [q, map_smul, rest, smul_smul]

end law

section light
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight

section swing_
variable {X : Type*} [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- If each pattern turns continuously and the rest has a law that is continuous in time, the whole is continuous in time. -/
theorem swing_cont {p : ℝ → X → ℂ} (hp : ∀ t x, ‖p t x‖ = 1) (cp : ∀ x, Continuous fun t => p t x) {R : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ w, Continuous fun t => R t w) (v : Store X W) : Continuous fun t => swing (p t) (hp t) (R t) v := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have sub_at : ∀ (a b : Store X W) n, (a - b) n = a n - b n := fun a b n => Measure.ae_count_iff.mp (Lp.coeFn_sub a b) n
  have sq : ∀ s, ‖swing (p s) (hp s) (R s) v - swing (p t) (hp t) (R t) v‖ ^ 2 = ∫ n, ‖p s n • R s (v n) - p t n • R t (v n)‖ ^ 2 ∂(Measure.count : Measure X) := fun s => by
    rw [← chance_all, chance, Measure.restrict_univ]
    simp only [sub_at, swing_at]
  have lim : Filter.Tendsto (fun s => ∫ n, ‖p s n • R s (v n) - p t n • R t (v n)‖ ^ 2 ∂(Measure.count : Measure X)) (nhds t) (nhds (∫ _, (0 : ℝ) ∂(Measure.count : Measure X))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun n => 2 ^ 2 * ‖v n‖ ^ 2) (Filter.Eventually.of_forall fun s => StronglyMeasurable.of_discrete.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun n => ?_) ((Lp.memLp v).norm.integrable_sq.const_mul _) (Filter.Eventually.of_forall fun n => ?_)
    · show _ ≤ 2 ^ 2 * ‖v n‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans_eq ?_) 2
      rw [norm_smul, norm_smul, hp, hp, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      ring
    · have := (tendsto_iff_norm_sub_tendsto_zero.mp (((cp n).smul (cont (v n))).tendsto t)).pow 2
      rwa [zero_pow two_ne_zero] at this
  rw [integral_zero] at lim
  have r := (lim.congr fun s => (sq s).symm).sqrt
  rw [Real.sqrt_zero] at r
  exact r.congr fun s => Real.sqrt_sq (norm_nonneg _)

end swing_

/-- An even turn is continuous in time. -/
theorem turn_cont (a : ℝ) : Continuous fun t : ℝ => turn (a * t) := by
  unfold turn
  fun_prop

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **The law of the waves with the matter beside them is continuous in time**, if the law of the matter is. -/
theorem field_cont (cont : ∀ w, Continuous fun t => R t w) (v : Field κ W) : Continuous fun t => law f R t v :=
  swing_cont (p := fun t n => turn (-energy f n * t)) (fun _ _ => turn_norm _) (fun _ => turn_cont _) cont v

/-- If the law of the matter does the same at every time, so does the law of the waves with the matter beside them. -/
theorem field_group (group : ∀ s t w, R (s + t) w = R s (R t w)) (s t : ℝ) (v : Field κ W) : law f R (s + t) v = law f R s (law f R t v) := same fun n => by
  rw [law_at, law_at, law_at, group, map_smul, smul_smul, mul_add, turn_add, mul_comm]

variable [CompleteSpace W]

/-- The energy between matter and true light can be measured. -/
theorem glow_sym (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) : adjoint (glow g N s) = glow g N s := sum_sym _ _

/-- **The law of true light and matter exists.** The matter is anything, with any law `R` that is continuous in time. It exchanges quanta with the waves of `s` through the lowering operators of the field. Nothing is asked of the energies. If `R` does the same at every time, so does the law of the whole. -/
theorem true_law (cont : ∀ w, Continuous fun t => R t w) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) :
    ∃ U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W, (Evolves (law f R) U fun _ => glow g N s) ∧ (∀ v, Continuous fun t => U t v) ∧ ((∀ a b w, R (a + b) w = R a (R b w)) → ∀ a b v, U (a + b) v = U a (U b v)) := by
  obtain ⟨U, h, c, group⟩ := fixed_law (field_cont (f := f) cont) (glow_sym g N s)
  exact ⟨U, h, c, fun r => group (field_group r)⟩

/-- The energy between matter and light can be measured, for hands of strength one. -/
theorem push_real (g : κ → W →L[ℂ] W) (s : Finset κ) : adjoint (push hand (fun k => beside (κ := κ) (g k)) s) = push hand (fun k => beside (κ := κ) (g k)) s := push_sym _ _ _

/-- **The law of light and matter exists**, for hands of strength one. Nothing is asked of the energies. -/
theorem light_law (cont : ∀ w, Continuous fun t => R t w) (g : κ → W →L[ℂ] W) (s : Finset κ) :
    ∃ U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W, (Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) ∧ (∀ v, Continuous fun t => U t v) ∧ ((∀ a b w, R (a + b) w = R a (R b w)) → ∀ a b v, U (a + b) v = U a (U b v)) := by
  obtain ⟨U, h, c, group⟩ := fixed_law (field_cont (f := f) cont) (push_real g s)
  exact ⟨U, h, c, fun r => group (field_group r)⟩

omit [Countable κ] in
/-- The force of a classical wave is continuous in time. -/
theorem drive_cont (g : κ → W →L[ℂ] W) (ω : κ → ℝ) (s : Finset κ) (w : κ → ℂ) : Continuous (drive g ω s w) := by
  have c : ∀ k, Continuous fun t : ℝ => (w k * turn (ω k * t)) • g k := fun k => (continuous_const.mul (turn_cont _)).smul continuous_const
  exact continuous_finset_sum _ fun k _ => (c k).add ((LinearIsometryEquiv.continuous adjoint).comp (c k))

omit [Countable κ] in
/-- **The law of the matter exists in every classical wave**, with any phases and any amplitudes `w k`. -/
theorem wave_law (cont : ∀ w, Continuous fun t => R t w) (g : κ → W →L[ℂ] W) (s : Finset κ) (w : κ → ℂ) : ∃ μ : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R μ (drive g (fun k => -f k) s w) :=
  exists_law cont (drive_sym _ _ _ _) fun _ => (drive_cont _ _ _ _).clm_apply continuous_const

omit [Countable κ] in
/-- The same for all histories of a mixture together. This is what `Atomlight.in_light`, `Truelight.any_light` and `Truelight.true_limit` ask for. -/
theorem wave_laws (cont : ∀ w, Continuous fun t => R t w) (g : κ → W →L[ℂ] W) (s : Finset κ) {J : Type*} (w : J → κ → ℂ) : ∃ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, ∀ j, Evolves R (μ j) (drive g (fun k => -f k) s (w j)) :=
  Classical.axiomOfChoice fun j => wave_law cont g s (w j)

section atom
variable {up low : W} {g : W →L[ℂ] W} {k : κ} {a e : ℝ}

omit [Countable κ] in
/-- One term of an interaction, taken apart. -/
theorem one_term {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (v v' b d : V →L[ℂ] V) (hv : adjoint v = v') (hd : adjoint d = d) (k : κ) (x : V) : (∑ _j ∈ ({k} : Finset κ), (v * (b * d) + adjoint (v * (b * d)))) x = v (b (d x)) + d (adjoint b (v' x)) := by
  rw [Finset.sum_singleton, Inlight.star_mul', Inlight.star_mul', hv, hd]
  rfl

/-- What the interaction with one wave of true light does. -/
theorem glow_one (g : W →L[ℂ] W) (N : κ → ℕ) (k : κ) (v : Field κ W) : glow (fun _ => g) N {k} v = beside g (hand k (dim k (N k) v)) + dim k (N k) (adjoint (hand k) (beside (adjoint g) v)) := by
  have h := one_term (V := Field κ W) (beside (κ := κ) g) (beside (κ := κ) (adjoint g)) (hand (W := W) k) (dim (W := W) k (N k)) (beside_star (κ := κ) g) (dim_star k (N k)) k v
  rw [← h, glow, Finset.sum_singleton, Finset.sum_singleton, strong]

omit [CompleteSpace W] in
/-- With a fixed pattern of quanta the strength of a wave is a number. -/
theorem dim_only (N : ℕ) (n : κ →₀ ℕ) (w : W) : dim k N (only n w) = (root N (n k) : ℂ) • only n w := by
  classical
  refine same fun m => ?_
  rw [dim_at, at_smul, only_at]
  split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]

/-- The energy between the atom and the wave is sharp in the state `shared`: it is `a` times the strength of `n k + 1` quanta. -/
theorem shared_glow (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (N : κ → ℕ) (n : κ →₀ ℕ) :
    glow (fun _ => g) N {k} (shared up low k n) = ((a * root (N k) (n k + 1) : ℝ) : ℂ) • shared up low k n := by
  have h : ∀ (m : κ →₀ ℕ) (w : W), hand k (only (m + Finsupp.single k 1) w) = only m w := fun m w => by rw [hand_take]; exact lower_only (σ := (· + Finsupp.single k 1)) (hσ := add_left_injective _) m w
  have z : ∀ m : κ →₀ ℕ, only m (0 : W) = 0 := fun m => by
    have := only_smul m (0 : ℂ) (0 : W)
    rwa [zero_smul, zero_smul] at this
  have more : (n + Finsupp.single k 1 : κ →₀ ℕ) k = n k + 1 := by rw [Finsupp.add_apply, Finsupp.single_eq_same]
  -- the atom is up: nothing can be taken in, one quantum can be given
  have gone : beside (κ := κ) g (hand k (only n up)) = 0 := same fun m => by
    classical
    have o := at_smul (0 : ℂ) (0 : Field κ W) m
    rw [zero_smul, zero_smul] at o
    rw [beside_at, hand_at, only_at, o]
    split_ifs
    · exact g2
    · exact map_zero g
  have one : glow (fun _ => g) N {k} (only n up) = ((a * root (N k) (n k + 1) : ℝ) : ℂ) • only (n + Finsupp.single k 1) low := by
    rw [glow_one, dim_only, map_smul, map_smul, gone, smul_zero, zero_add, beside_only, g3, hand_take, put_only, dim_only, more, only_smul, smul_smul, mul_comm, Complex.ofReal_mul]
  have two : glow (fun _ => g) N {k} (only (n + Finsupp.single k 1) low) = ((a * root (N k) (n k + 1) : ℝ) : ℂ) • only n up := by
    rw [glow_one, dim_only, map_smul, map_smul, h, beside_only, beside_only, g1, g4, z, map_zero, map_zero, add_zero, more, only_smul, smul_smul, mul_comm, Complex.ofReal_mul]
  rw [shared, map_smul, map_add, one, two, ← smul_add, smul_comm, add_comm (only (n + Finsupp.single k 1) low)]

omit [CompleteSpace W] in
/-- Without the interaction the state `shared` only turns, because the distance of the two levels is the energy of a quantum. -/
theorem shared_turns (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (n : κ →₀ ℕ) (t : ℝ) : law f R t (shared up low k n) = turn (-(energy f n + e + f k) * t) • shared up low k n := by
  have e1 : -(e + f k) * t + -energy f n * t = -(energy f n + e + f k) * t := by ring
  have e2 : -e * t + -energy f (n + Finsupp.single k 1) * t = -(energy f n + e + f k) * t := by rw [energy_add, energy_one, Nat.cast_one]; ring
  rw [shared, map_smul, map_add, law_only, law_only, r1, r2, only_smul, only_smul, smul_smul, smul_smul, ← turn_add, ← turn_add, e1, e2, ← smul_add, smul_comm]

/-- **An atom in true light, with any number of quanta.** The atom has the levels `low` and `up`, and their distance is the energy `f k` of a quantum. Either the atom is up and there are the quanta `n`, or it is down and the wave `k` has one quantum more. Under every law `U` of atom and true light this state never changes. The mean energy between the atom and the wave is `a` times the strength of `n k + 1` quanta. It is not zero for any number of quanta, if `a` and `N k` are not zero. -/
theorem atom (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (a0 : a ≠ 0) {N : κ → ℕ} (N0 : N k ≠ 0)
    {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (n : κ →₀ ℕ) {Φ : Field κ W} (hΦ : Φ = shared up low k n) :
    ‖Φ‖ = 1 ∧ (∀ t, ∃ p : ℂ, U t Φ = p • Φ) ∧ ⟪Φ, glow (fun _ => g) N {k} Φ⟫_ℂ = ((a * root (N k) (n k + 1) : ℝ) : ℂ) ∧ ⟪Φ, glow (fun _ => g) N {k} Φ⟫_ℂ ≠ 0 := by
  have one : ‖Φ‖ = 1 := by rw [hΦ]; exact shared_one hu hl n
  have sharp : glow (fun _ => g) N {k} Φ = ((a * root (N k) (n k + 1) : ℝ) : ℂ) • Φ := by rw [hΦ]; exact shared_glow g1 g2 g3 g4 N n
  have mean : ⟪Φ, glow (fun _ => g) N {k} Φ⟫_ℂ = ((a * root (N k) (n k + 1) : ℝ) : ℂ) := by
    rw [sharp, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
    simp
  have pos : 0 < root (N k) (n k + 1) := by
    refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
    · exact_mod_cast lt_min (Nat.succ_pos _) (Nat.pos_of_ne_zero N0)
    · exact_mod_cast Nat.pos_of_ne_zero N0
  refine ⟨one, fun t => ⟨_, sharp_rests hU sharp (p := fun t => turn (-(energy f n + e + f k) * t)) (fun t => by rw [hΦ]; exact shared_turns r1 r2 n t) t⟩, mean, ?_⟩
  rw [mean]
  exact_mod_cast mul_ne_zero a0 pos.ne'

end atom

section two
variable {f : κ → ℝ} {k : κ}

/-- The states of an atom with two levels: one number for each level. `true` is the upper one. -/
abbrev Two := Store Bool ℂ

/-- The atom in one of its levels. -/
noncomputable def level (b : Bool) : Two := only b 1

/-- The step from the lower level to the upper one, with the strength `a`. -/
noncomputable def climb (a : ℝ) : Two →L[ℂ] Two := (innerSL ℂ (level false)).smulRight ((a : ℂ) • level true)

/-- The law of the atom alone. The lower level has the energy zero, and the upper one has the energy `q`. -/
noncomputable def beats (q t : ℝ) : Two ≃ₗᵢ[ℂ] Two := swing (fun b => turn ((if b then -q else 0) * t)) (fun _ => turn_norm _) (LinearIsometryEquiv.refl ℂ ℂ)

/-- The two levels are perpendicular states of length one. -/
theorem level_inner (b c : Bool) : ⟪level b, level c⟫_ℂ = if b = c then 1 else 0 := by
  rw [level, only_inner, level, only_at]
  split_ifs <;> simp

/-- Each level is a state of length one. -/
theorem level_one (b : Bool) : ‖level b‖ = 1 := by
  have h : ‖level b‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, level_inner, if_pos rfl]
    exact RCLike.one_re
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- What the step up does. -/
theorem climb_at (a : ℝ) (v : Two) : climb a v = ⟪level false, v⟫_ℂ • (a : ℂ) • level true := rfl

/-- The reverse of the step up is the step down. -/
theorem climb_back (a : ℝ) (v : Two) : adjoint (climb a) v = ⟪level true, v⟫_ℂ • (a : ℂ) • level false := ext_inner_left ℂ fun u => by
  rw [adjoint_inner_right, climb_at, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_conj_symm, Complex.conj_ofReal]
  ring

/-- Each level turns with its own energy. -/
theorem beats_level (q t : ℝ) (b : Bool) : beats q t (level b) = turn ((if b then -q else 0) * t) • level b := same fun c => by
  rw [beats, swing_at, at_smul, level, only_at]
  by_cases h : c = b
  · subst h; rfl
  · rw [if_neg h, map_zero, smul_zero, smul_zero]

/-- The law of the atom alone is continuous in time. -/
theorem beats_cont (q : ℝ) (v : Two) : Continuous fun t => beats q t v := by
  have h1 : ∀ (t : ℝ) (b : Bool), ‖turn ((if b then -q else 0) * t)‖ = 1 := fun _ _ => turn_norm _
  have h2 : ∀ b : Bool, Continuous fun t : ℝ => turn ((if b then -q else 0) * t) := fun _ => turn_cont _
  have h3 : ∀ w : ℂ, Continuous fun _ : ℝ => (LinearIsometryEquiv.refl ℂ ℂ) w := fun _ => continuous_const
  have h := swing_cont (X := Bool) (W := ℂ) h1 h2 h3 v
  exact h

/-- The law of the atom alone does the same at every time. -/
theorem beats_group (q s t : ℝ) (v : Two) : beats q (s + t) v = beats q s (beats q t v) := same fun b => by
  rw [beats, beats, beats, swing_at, swing_at, swing_at, mul_add, turn_add, mul_comm, mul_smul]
  rfl

/-- **The theorems about true light speak about something.** Take any field, any wave `k` in it, any strength `a` that is not zero, and any quanta `n`. There is a law `U` of an atom with two levels and true light. It does not depend on time. Nothing ever changes in the state in which atom and wave share one quantum. The mean energy between atom and light is not zero. And the law of the atom exists in every classical wave. -/
theorem real_atom (f : κ → ℝ) (k : κ) {a : ℝ} (a0 : a ≠ 0) {N : κ → ℕ} (N0 : N k ≠ 0) (n : κ →₀ ℕ) :
    ∃ U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two, (Evolves (law f (beats (f k))) U fun _ => glow (fun _ => climb a) N {k}) ∧ (∀ s t v, U (s + t) v = U s (U t v)) ∧
      (∃ Φ : Field κ Two, Φ = shared (level true) (level false) k n ∧ ‖Φ‖ = 1 ∧ (∀ t, ∃ p : ℂ, U t Φ = p • Φ) ∧ ⟪Φ, glow (fun _ => climb a) N {k} Φ⟫_ℂ ≠ 0) ∧
      ∀ w : κ → ℂ, ∃ μ : ℝ → Two ≃ₗᵢ[ℂ] Two, Evolves (beats (f k)) μ (drive (fun _ => climb a) (fun k => -f k) {k} w) := by
  obtain ⟨U, hU, -, group⟩ := true_law (f := f) (beats_cont (f k)) (fun _ => climb a) N {k}
  obtain ⟨h1, h2, -, h4⟩ := atom (e := 0) (f := f) (R := beats (f k)) (level_one true) (level_one false)
    (by rw [climb_at, level_inner, if_pos rfl, one_smul]) (by rw [climb_at, level_inner, if_neg (by decide), zero_smul])
    (by rw [climb_back, level_inner, if_pos rfl, one_smul]) (by rw [climb_back, level_inner, if_neg (by decide), zero_smul])
    (fun t => by rw [beats_level, if_pos rfl, zero_add]) (fun t => by rw [beats_level, if_neg (by decide), neg_zero]) a0 N0 hU n rfl
  exact ⟨U, hU, group (beats_group _), ⟨_, rfl, h1, h2, h4⟩, wave_law (beats_cont (f k)) _ _⟩

end two

end light

#print axioms back_cont
#print axioms Goes.add
#print axioms Goes.smul
#print axioms seen_cont
#print axioms goes_at
#print axioms Goes.kept
#print axioms Goes.meet
#print axioms exists_law
#print axioms goes_of
#print axioms one_law
#print axioms law_cont
#print axioms steady
#print axioms fixed_law
#print axioms sharp_rests
#print axioms swing_cont
#print axioms turn_cont
#print axioms field_cont
#print axioms field_group
#print axioms glow_sym
#print axioms true_law
#print axioms push_real
#print axioms light_law
#print axioms drive_cont
#print axioms wave_law
#print axioms wave_laws
#print axioms one_term
#print axioms glow_one
#print axioms dim_only
#print axioms shared_glow
#print axioms shared_turns
#print axioms atom
#print axioms level_inner
#print axioms level_one
#print axioms climb_at
#print axioms climb_back
#print axioms beats_level
#print axioms beats_cont
#print axioms beats_group
#print axioms real_atom
end Lawstands
