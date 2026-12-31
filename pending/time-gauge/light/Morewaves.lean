import Lawstands
import Onestate

/- **More waves that stay empty.** A state of matter and one wave is put into a space with more waves, in which the other waves are empty. If the state never changes, it never changes there either (`more_rests`). A constant energy of the matter is allowed as well. -/
namespace Morewaves
open scoped InnerProductSpace
open MeasureTheory
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Travels Atomlight Truecounts Truelight Onestate
open Lawstands (glow_one)

/-- If a map undoes its adjoint, the adjoint changes no length. -/
theorem back_norm {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V'] (T : V →L[ℂ] V') (x : V') (h : T (adjoint T x) = x) : ‖adjoint T x‖ = ‖x‖ := by
  have e : ⟪adjoint T x, adjoint T x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [adjoint_inner_left, h]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) x, e]

section pick
variable {X Y : Type*} [Countable X] [Countable Y] [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [Countable X] [Countable Y] in
theorem fewer [Countable X] {σ : X → Y} (hσ : Function.Injective σ) : Measure.map σ (Measure.count : Measure X) = Measure.count.restrict (Set.range σ) := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable σ) hs, Measure.restrict_apply hs, ← Set.image_preimage_eq_inter_range, Measure.count_injective_image hσ]

omit [InnerProductSpace ℂ W] in
theorem taken {σ : X → Y} (hσ : Function.Injective σ) (f : Y → W) : eLpNorm (fun x => f (σ x)) 2 (Measure.count : Measure X) = eLpNorm f 2 (Measure.count.restrict (Set.range σ)) := by
  rw [← fewer hσ]
  exact (eLpNorm_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable (measurable_of_countable σ).aemeasurable).symm

omit [InnerProductSpace ℂ W] in
theorem taken_mem {σ : X → Y} (hσ : Function.Injective σ) (f : Store Y W) : MemLp (fun x => f (σ x)) 2 (Measure.count : Measure X) := by
  refine ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [taken hσ]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (Lp.memLp f).2

/-- What is found at the pattern `σ x` is put at the pattern `x`. What is found elsewhere is lost. -/
noncomputable def pick (σ : X → Y) (hσ : Function.Injective σ) : Store Y W →L[ℂ] Store X W :=
  LinearMap.mkContinuous
    { toFun := fun f => (taken_mem hσ f).toLp _
      map_add' := fun f g => same fun x => by rw [at_, at_add, at_add, at_, at_]
      map_smul' := fun c f => same fun x => by rw [at_, at_smul, RingHom.id_apply, at_smul, at_] } 1 fun f => by
    rw [one_mul]
    show ‖(taken_mem hσ f).toLp _‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, taken hσ]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self)

variable {σ : X → Y} (hσ : Function.Injective σ)

theorem pick_at (f : Store Y W) (x : X) : pick σ hσ f x = f (σ x) := at_ (taken_mem hσ f) x

variable [CompleteSpace W]

/-- The way back: what was at `x` is put at `σ x`. -/
theorem lay_at (f : Store X W) (x : X) : adjoint (pick σ hσ) f (σ x) = f x := by
  classical
  refine ext_inner_left ℂ fun w => ?_
  have e : pick σ hσ (only (σ x) w) = only x w := same fun y => by
    rw [pick_at, only_at, only_at]
    simp [hσ.eq_iff]
  rw [← only_inner, adjoint_inner_right, e, only_inner]

/-- A pattern that is no `σ x` gets nothing. -/
theorem lay_none (f : Store X W) {y : Y} (hy : ∀ x, σ x ≠ y) : adjoint (pick σ hσ) f y = 0 := by
  classical
  refine ext_inner_left ℂ fun w => ?_
  have e : pick σ hσ (only y w) = 0 := same fun x => by
    rw [pick_at, only_at, if_neg (hy x)]
    exact (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure X)) x).symm
  rw [← only_inner, adjoint_inner_right, e, inner_zero_left, inner_zero_right]

/-- Nothing is lost. -/
theorem lay_norm (f : Store X W) : ‖adjoint (pick σ hσ) f‖ = ‖f‖ := back_norm _ f (same fun x => by rw [pick_at, lay_at])
end pick

section carried
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']

/-- **A law is carried from one space to another.** If a map fits to the free laws and to the additional energies, it fits to the whole laws. -/
theorem carried {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {U₀' U' : ℝ → V' ≃ₗᵢ[ℂ] V'} {H : ℝ → V →L[ℂ] V} {H' : ℝ → V' →L[ℂ] V'} (h : Evolves U₀ U H) (h' : Evolves U₀' U' H') (J : V →L[ℂ] V') {c : ℝ}
    (turns : ∀ t x, U₀' t (J x) = turn (c * t) • J (U₀ t x)) (com : ∀ t x, H' t (J x) = J (H t x)) (t : ℝ) (x : V) : U' t (J x) = turn (c * t) • J (U t x) := by
  have z : ∀ t, turn (c * t) * turn (-c * t) = 1 := fun t => by rw [← turn_add, neg_mul, neg_add_cancel]; simp [turn]
  have back : ∀ t y, (U₀' t).symm (J y) = turn (-c * t) • J ((U₀ t).symm y) := fun t y => by
    rw [Onlywaves.back_eq, map_smul, turns, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_comm, z, one_smul]
  have on : ∀ t, U₀' t (J ((U₀ t).symm (U t x))) = turn (c * t) • J (U t x) := fun t => by rw [turns, LinearIsometryEquiv.apply_symm_apply]
  have p := Onlywaves.path h' (y := fun t => J ((U₀ t).symm (U t x))) (x := J x) (by beta_reduce; rw [h.start, LinearIsometryEquiv.symm_apply_apply]) (fun t => by
    refine (((J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h.moves x t))).congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars', on, map_smul, map_smul, com, map_smul, back, smul_smul (turn (c * t)), z, one_smul]) t
  rw [p, on]

omit [CompleteSpace V] in
/-- If a law turns all terms of a sum in the same way, it turns the sum. -/
theorem all_turn (U : V ≃ₗᵢ[ℂ] V) (c z : ℂ) (K : ℕ) (x : ℕ → V) (h : ∀ i, U (x i) = z • x i) : U (c • ∑ i ∈ Finset.range K, x i) = z • c • ∑ i ∈ Finset.range K, x i := by
  rw [map_smul, map_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.smul_sum, smul_comm]
end carried

section waves
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {l : κ}

/-- The quanta of the one wave are quanta of the wave `l`. -/
noncomputable def there (l : κ) (m : Unit →₀ ℕ) : κ →₀ ℕ := Finsupp.single l (m ())

omit [Countable κ] in
theorem there_inj (l : κ) : Function.Injective (there l) := fun a b h => Finsupp.ext fun _ => by
  have := DFunLike.congr_fun h l
  rwa [there, there, Finsupp.single_eq_same, Finsupp.single_eq_same] at this

/-- **The state with further waves**, which are empty. -/
noncomputable def lay (l : κ) : Field Unit Q →L[ℂ] Field κ Q := adjoint (pick (there l) (there_inj l))

theorem lay_there (v : Field Unit Q) (m : Unit →₀ ℕ) : lay l v (there l m) = v m := lay_at _ v m

theorem lay_else (v : Field Unit Q) {n : κ →₀ ℕ} (h : ∀ m, there l m ≠ n) : lay l v n = 0 := lay_none _ v h

theorem lay_one (v : Field Unit Q) : ‖lay l v‖ = ‖v‖ := lay_norm _ v

/-- The other waves are empty. -/
theorem lay_empty (v : Field Unit Q) (n : κ →₀ ℕ) (hn : lay l v n ≠ 0) (i : κ) (il : i ≠ l) : n i = 0 := by
  by_contra no
  refine hn (lay_else v fun m e => no ?_)
  rw [← e, there, Finsupp.single_eq_of_ne il]

/-- To compare two states it is enough to look at the patterns with quanta in the wave `l` alone, and at those with others. -/
theorem lay_same {x : Field κ Q} {v : Field Unit Q} (h : ∀ m, x (there l m) = v m) (h' : ∀ n, (∀ m, there l m ≠ n) → x n = 0) : x = lay l v := same fun n => by
  by_cases e : ∃ m, there l m = n
  · obtain ⟨m, rfl⟩ := e
    rw [h, lay_there]
  · push_neg at e
    rw [h' n e, lay_else v e]

omit [Countable κ] in
theorem there_add (m : Unit →₀ ℕ) (i : ℕ) : there l (m + Finsupp.single () i) = there l m + Finsupp.single l i := by rw [there, there, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_add]

omit [Countable κ] in
/-- One quantum more in the wave `l` does not fill another wave. -/
theorem there_not {n : κ →₀ ℕ} (h : ∀ m, there l m ≠ n) (i : ℕ) (m : Unit →₀ ℕ) : there l m ≠ n + Finsupp.single l i := fun e => h (Finsupp.single () (n l)) <| Finsupp.ext fun j => by
  rw [there, Finsupp.single_eq_same]
  by_cases jl : j = l
  · rw [jl, Finsupp.single_eq_same]
  · have := DFunLike.congr_fun e j
    rw [there, Finsupp.single_eq_of_ne jl, Finsupp.add_apply, Finsupp.single_eq_of_ne jl, add_zero] at this
    rw [Finsupp.single_eq_of_ne jl, ← this]

theorem lay_beside (B : Q →L[ℂ] Q) (v : Field Unit Q) : beside B (lay l v) = lay l (beside B v) :=
  lay_same (fun m => by rw [beside_at, lay_there, beside_at]) fun n h => by rw [beside_at, lay_else v h, map_zero]

theorem lay_dim (N : ℕ) (v : Field Unit Q) : dim l N (lay l v) = lay l (dim () N v) :=
  lay_same (fun m => by rw [dim_at, lay_there, dim_at, there, Finsupp.single_eq_same]) fun n h => by rw [dim_at, lay_else v h, smul_zero]

theorem lay_hand (v : Field Unit Q) : hand l (lay l v) = lay l (hand () v) :=
  lay_same (fun m => by rw [hand_at, hand_at, ← there_add, lay_there]) fun n h => by rw [hand_at, lay_else v (there_not h 1)]

theorem lay_put (v : Field Unit Q) : adjoint (hand (W := Q) l) (lay l v) = lay l (adjoint (hand (W := Q) ()) v) := by
  rw [hand_take, hand_take]
  refine lay_same (fun m => ?_) fun n h => ?_
  · by_cases o : Finsupp.single () 1 ≤ m
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single () 1 := ⟨m - Finsupp.single () 1, (tsub_add_cancel_of_le o).symm⟩
      rw [there_add, put_at, put_at, lay_there]
    · rw [put_none _ _ o, put_none _ _ fun o' => o fun u => ?_]
      have := o' l
      rw [there, Finsupp.single_eq_same, Finsupp.single_eq_same] at this
      show (Finsupp.single () 1 : Unit →₀ ℕ) () ≤ m ()
      rwa [Finsupp.single_eq_same]
  · by_cases o : Finsupp.single l 1 ≤ n
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + Finsupp.single l 1 := ⟨n - Finsupp.single l 1, (tsub_add_cancel_of_le o).symm⟩
      rw [put_at, lay_else v fun m e => h (m + Finsupp.single () 1) (by rw [there_add, e])]
    · exact put_none _ _ o

/-- The matter does the same to the wave `l`. -/
theorem lay_glow (g : Q →L[ℂ] Q) (N : κ → ℕ) (v : Field Unit Q) : glow (fun _ => g) N {l} (lay l v) = lay l (glow (fun _ => g) (fun _ => N l) {()} v) := by
  rw [glow_one, glow_one, lay_dim, lay_hand, lay_beside, lay_beside, lay_put, lay_dim, map_add]

theorem lay_ticks {f : κ → ℝ} {P P' : ℝ → Q ≃ₗᵢ[ℂ] Q} {e : ℝ} (hP : ∀ t q, P' t q = turn (-e * t) • P t q) (t : ℝ) (v : Field Unit Q) : law f P' t (lay l v) = turn (-e * t) • lay l (law (fun _ => f l) P t v) := by
  rw [← map_smul]
  refine lay_same (fun m => ?_) fun n h => by rw [law_at, lay_else v h, map_zero, smul_zero]
  have en : energy f (there l m) = energy (fun _ => f l) m := by
    have : m = Finsupp.single () (m ()) := Finsupp.ext fun _ => by rw [Finsupp.single_eq_same]
    rw [there, energy_one, this, energy_one, Finsupp.single_eq_same]
  rw [law_at, lay_there, at_smul, law_at, hP, en, smul_comm]

/-- **A state that never changes stays one if there are more waves**, and also if the matter has a further constant energy `e`. `U'` is the law of the matter with one wave, and `U` is its law with all waves. -/
theorem more_rests {f : κ → ℝ} {P P' : ℝ → Q ≃ₗᵢ[ℂ] Q} {e E : ℝ} (hP : ∀ t q, P' t q = turn (-e * t) • P t q) {g : Q →L[ℂ] Q} {N : κ → ℕ} {U' : ℝ → Field Unit Q ≃ₗᵢ[ℂ] Field Unit Q} {U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} (hU' : Evolves (law (fun _ => f l) P) U' fun _ => glow (fun _ => g) (fun _ => N l) {()}) (hU : Evolves (law f P') U fun _ => glow (fun _ => g) N {l}) {v : Field Unit Q} (rest : ∀ t, U' t v = turn (-E * t) • v) (t : ℝ) : U t (lay l v) = turn (-(E + e) * t) • lay l v := by
  have c := carried hU' hU (lay l) (c := -e) (fun t x => lay_ticks hP t x) (fun _ x => lay_glow g N x) t v
  rw [c, rest, map_smul, smul_smul, ← turn_add]
  congr 2
  ring

end waves

#print axioms back_norm
#print axioms fewer
#print axioms taken
#print axioms taken_mem
#print axioms pick_at
#print axioms lay_at
#print axioms lay_none
#print axioms lay_norm
#print axioms carried
#print axioms all_turn
#print axioms there_inj
#print axioms lay_there
#print axioms lay_else
#print axioms lay_one
#print axioms lay_empty
#print axioms lay_same
#print axioms there_add
#print axioms there_not
#print axioms lay_beside
#print axioms lay_dim
#print axioms lay_hand
#print axioms lay_put
#print axioms lay_glow
#print axioms lay_ticks
#print axioms more_rests
end Morewaves
