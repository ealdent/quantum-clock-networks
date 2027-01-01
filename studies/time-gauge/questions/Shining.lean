import Lifetime
import Sectors

/- A closed universe with light as a quantum field, with all its infinitely many waves. How long is there time in it? -/
namespace Shining
open Kasner MeasureTheory Filter Metric Flight Founded Curved Solved Generate Stretched Packets HowLong Typical Bare Beats Chance Returns Untold Duration Lifetime Sectors
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

section one
variable {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {w : I → ℤ} {E : ℝ} {V : ℝ → J →ₗᵢ[ℂ] J}

/-- All states of one sector. -/
def sector (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) : Submodule ℂ J := (LinearMap.range j.toLinearMap).topologicalClosure

instance : CompleteSpace (sector j) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [DecidableEq I] [CompleteSpace J] in
theorem sector_has (f : State (volume : Measure (I → ℝ))) : j f ∈ sector j := Submodule.le_topologicalClosure _ ⟨f, rfl⟩

/-- The energy operator does not lead out of the sector. -/
theorem sector_later (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V) {t : ℝ} (t0 : 0 ≤ t) {x : J} (hx : x ∈ sector j) : V t x ∈ sector j := by
  obtain ⟨p, hp⟩ := packets j
  have pin : ∀ z, p z ∈ sector j := fun z => (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hp z) (Eventually.of_forall fun n => sector_has _)
  let A : State (volume : Measure (I → ℝ)) →ₗ[ℂ] (sector j)ᗮ := ((sector j)ᗮ.orthogonalProjection.toLinearMap ∘ₗ (V t).toLinearMap) ∘ₗ j.toLinearMap
  have zero : ∀ f, A f = 0 := all A zero_le_one (fun f => by
      show ‖(sector j)ᗮ.orthogonalProjection (V t (j f))‖ ≤ _
      refine ((sector j)ᗮ.norm_orthogonalProjection_apply_le _).trans ?_
      rw [(V t).norm_map, j.norm_map, one_mul]) fun z => by
      have h : V t (p z) ∈ sector j := by rw [goes e hp z t0]; exact (sector j).smul_mem _ (pin _)
      have q : (sector j)ᗮ.orthogonalProjection (V t (p z)) = 0 := Submodule.orthogonalProjection_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal _ h)
      have := (((sector j)ᗮ.orthogonalProjection.continuous.comp (V t).continuous).tendsto (p z)).comp (hp z)
      rwa [show ((sector j)ᗮ.orthogonalProjection ∘ V t) (p z) = 0 from q] at this
  have cl : IsClosed {x | V t x ∈ sector j} := (Submodule.isClosed_topologicalClosure _).preimage (V t).continuous
  refine closure_minimal (s := (LinearMap.range j.toLinearMap : Set J)) ?_ cl hx
  rintro _ ⟨f, rfl⟩
  have := Submodule.orthogonalProjection_eq_zero_iff.mp (zero f)
  rwa [Submodule.orthogonal_orthogonal] at this

theorem sector_stays (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V) (t : ℝ) : ∀ x ∈ sector j, V t x ∈ sector j := by
  -- After the time `2π` each state of the sector is what it was, up to a factor.
  set c := phase (2 * Real.pi * rest (fun i => (w i : ℝ)) E)
  have c0 : c ≠ 0 := fun h => by have := phase_norm (2 * Real.pi * rest (fun i => (w i : ℝ)) E); rw [show phase _ = 0 from h, norm_zero] at this; exact zero_ne_one this
  have round : ∀ x ∈ sector j, V (2 * Real.pi) x = c • x := fun x hx => by
    refine closure_minimal (s := (LinearMap.range j.toLinearMap : Set J)) (t := {x | V (2 * Real.pi) x = c • x}) ?_ (isClosed_eq (V _).continuous (continuous_const_smul c)) hx
    rintro _ ⟨f, rfl⟩
    have := image e (t := 2 * Real.pi) (by positivity) (s := fun _ => 1) (fun _ => by norm_num) (fun i => by
      have h := half_phase (2 * w i)
      rw [show 2 * Real.pi * (w i : ℝ) = Real.pi * ((2 * w i : ℤ) : ℝ) by push_cast; ring, h]; unfold half; rw [zpow_mul]; norm_num) f
    rw [show flip (fun _ : I => (by norm_num : (1 : ℝ) * 1 = 1)) f = f from Kasner.ext fun x => congrArg f (funext fun i => one_mul _)] at this
    exact this
  have back : ∀ x ∈ sector j, V (-(2 * Real.pi)) x = c⁻¹ • x := fun x hx => by
    refine (V (2 * Real.pi)).injective ?_
    rw [← e.add, add_neg_cancel, e.none, map_smul, round x hx, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have steps : ∀ (n : ℕ) (t : ℝ), 0 ≤ t + n * (2 * Real.pi) → ∀ x ∈ sector j, V t x ∈ sector j := fun n => by
    induction n with
    | zero => exact fun t h x hx => sector_later e (by simpa using h) hx
    | succ n ih =>
      intro t h x hx
      have := ih (t + 2 * Real.pi) (by push_cast at h; linarith) _ ((sector j).smul_mem c⁻¹ hx)
      rwa [← back x hx, ← e.add, add_neg_cancel_right] at this
  obtain ⟨n, hn⟩ := exists_nat_ge (-t / (2 * Real.pi))
  exact steps n t (by rw [div_le_iff₀ Real.two_pi_pos] at hn; linarith)

/-- The sector as a universe of its own. -/
noncomputable def own (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] sector j where
  toFun f := ⟨j f, sector_has f⟩
  map_add' f g := Subtype.ext (map_add j f g)
  map_smul' z f := Subtype.ext (map_smul j z f)
  norm_map' f := j.norm_map f

omit [DecidableEq I] [CompleteSpace J] in
theorem own_dense : DenseRange (own j) := fun x => by
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (show (x : J) ∈ closure (LinearMap.range j.toLinearMap : Set J) from x.2) ε e
  exact ⟨own j f, ⟨f, rfl⟩, h⟩

theorem own_energy (e : Energy j (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) V) : Energy (own j) (rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) E)) (part V (sector j) (sector_stays e)) := by
  have m := Duration.part_motion ⟨e.none, e.add, e.cont⟩ (sector_stays e)
  refine ⟨m.none, m.add, m.cont, fun f g fs hg => ?_⟩
  have := ((sector j).orthogonalProjection.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (e.acts f g fs hg)
  have k : ∀ y : sector j, (sector j).orthogonalProjection (y : J) = y := Submodule.orthogonalProjection_mem_subspace_eq_self
  have a : (((sector j).orthogonalProjection.restrictScalars ℝ) ∘ fun t => V t (j f)) = fun t => part V (sector j) (sector_stays e) t (own j f) := funext fun t => k (part V (sector j) (sector_stays e) t (own j f))
  rw [a] at this
  exact this.congr_deriv (k (-Complex.I • own j g))

end one

section many
variable {B : Type*} {j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {w : I → ℤ} {N : B → ℤ} {E₀ : ℝ} {V : ℝ → J →ₗᵢ[ℂ] J} {ε : ℂ}

/-- The constraint in a sector whose light has the energy `E₀ + n`: the size and what else swings, as in `Lifetime`. -/
noncomputable def law (w : I → ℤ) (E₀ : ℝ) (n : ℤ) : ((I → ℝ) → ℂ) → (I → ℝ) → ℂ := rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) (E₀ + n))

/-- **The states of the closed universe.** A size below zero with all fields turned round is the same universe as the size above zero, seen from the opposite side. In the sector `b` the turn multiplies the state of light by `1` or `-1`, as `N b` is even or odd. -/
noncomputable def shared (j : B → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (w : I → ℤ) (N : B → ℤ) (ε : ℂ) : Submodule ℂ J :=
  (Submodule.span ℂ (⋃ b, (j b) '' {f | Lifetime.flip (fun i => half_sq (w i)) f = (ε * half (N b)) • f})).topologicalClosure

/-- The factor that all states have in common after the time `π`. -/
noncomputable def common (w : I → ℤ) (E₀ : ℝ) : ℂ := phase (Real.pi * rest (fun i => (w i : ℝ)) E₀)

omit [DecidableEq I] in
theorem common_ne : common w E₀ ≠ 0 := fun h => by have := phase_norm (Real.pi * rest (fun i => (w i : ℝ)) E₀); rw [show phase _ = 0 from h, norm_zero] at this; exact zero_ne_one this

omit [DecidableEq I] in
theorem common_at (n : ℤ) : phase (Real.pi * rest (fun i => (w i : ℝ)) (E₀ + n)) = common w E₀ * half n := by
  rw [show Real.pi * rest (fun i => (w i : ℝ)) (E₀ + n) = Real.pi * rest (fun i => (w i : ℝ)) E₀ + Real.pi * n by unfold rest; ring, phase_add, half_phase]; rfl

theorem half_two (n : ℤ) : (half n : ℂ) * half n = 1 := by exact_mod_cast half_sq n

omit [CompleteSpace J] in
theorem turn (e : ∀ b, Energy (j b) (law w E₀ (N b)) V) [CompleteSpace J] (b : B) (f : State (volume : Measure (I → ℝ))) : V Real.pi (j b f) = (common w E₀ * half (N b)) • j b (Lifetime.flip (fun i => half_sq (w i)) f) := by
  rw [image (e b) Real.pi_pos.le (fun i => half_sq (w i)) fun i => half_phase (w i), common_at]

/-- The states of the closed universe are those that are again what they were, up to one common factor, after the time `π`. -/
theorem shared_iff (s : Split j) (e : ∀ b, Energy (j b) (law w E₀ (N b)) V) (ε2 : ε * ε = 1) (x : J) : x ∈ shared j w N ε ↔ V Real.pi x = (common w E₀ * ε) • x := by
  set c := common w E₀
  have c0 : c ≠ 0 := common_ne
  constructor
  · intro hx
    have le : shared j w N ε ≤ LinearMap.ker ((V Real.pi).toLinearMap - (c * ε) • LinearMap.id) := Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.iUnion_subset fun b => by
      rintro _ ⟨f, hf, rfl⟩
      show V Real.pi (j b f) - (c * ε) • j b f = 0
      rw [turn e, show Lifetime.flip _ f = _ from hf, map_smul, smul_smul, show c * half (N b) * (ε * half (N b)) = c * ε * (half (N b) * half (N b)) by ring, half_two, mul_one, sub_self])) (isClosed_singleton.preimage (((V Real.pi).continuous).sub (continuous_const_smul (c * ε))))
    exact sub_eq_zero.mp (le hx)
  · intro hx
    let T : J →ₗ[ℂ] J := (2⁻¹ : ℂ) • (LinearMap.id + (ε * c⁻¹) • (V Real.pi).toLinearMap)
    have cT : Continuous T := (continuous_id.add ((V Real.pi).continuous.const_smul _)).const_smul _
    have fx : T x = x := by
      show (2⁻¹ : ℂ) • (x + (ε * c⁻¹) • V Real.pi x) = x
      rw [hx, smul_smul, show ε * c⁻¹ * (c * ε) = 1 by rw [show ε * c⁻¹ * (c * ε) = ε * ε * (c⁻¹ * c) by ring, ε2, inv_mul_cancel₀ c0, one_mul], one_smul, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← fx]
    refine closure_minimal (s := (Submodule.span ℂ (⋃ b, Set.range (j b)) : Set J)) (t := {x | T x ∈ shared j w N ε}) ?_ ((Submodule.isClosed_topologicalClosure _).preimage cT) (s.full x)
    refine Submodule.span_le (p := (shared j w N ε).comap T) |>.mpr (Set.iUnion_subset fun b => ?_)
    rintro _ ⟨f, rfl⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨b, (2⁻¹ : ℂ) • (f + (ε * half (N b)) • Lifetime.flip (fun i => half_sq (w i)) f), ?_, ?_⟩))
    · have q : (ε * half (N b)) * (ε * half (N b)) = 1 := by rw [show (ε * half (N b)) * (ε * half (N b)) = ε * ε * (half (N b) * half (N b)) by ring, ε2, half_two, mul_one]
      show Lifetime.flip _ ((2⁻¹ : ℂ) • (f + (ε * half (N b)) • Lifetime.flip _ f)) = (ε * half (N b)) • ((2⁻¹ : ℂ) • (f + (ε * half (N b)) • Lifetime.flip _ f))
      rw [map_smul, map_add, map_smul, flip_twice, smul_comm (ε * half (N b)) (2⁻¹ : ℂ), smul_add (ε * half (N b)), smul_smul (ε * half (N b)) (ε * half (N b)), q, one_smul, add_comm]
    · show j b ((2⁻¹ : ℂ) • (f + (ε * half (N b)) • Lifetime.flip _ f)) = (2⁻¹ : ℂ) • (j b f + (ε * c⁻¹) • V Real.pi (j b f))
      rw [turn e, map_smul, map_add, map_smul, smul_smul (ε * c⁻¹), show ε * c⁻¹ * (c * half (N b)) = ε * half (N b) * (c⁻¹ * c) by ring, inv_mul_cancel₀ c0, mul_one]

theorem shared_stays (s : Split j) (m : Motion V) (e : ∀ b, Energy (j b) (law w E₀ (N b)) V) (ε2 : ε * ε = 1) (t : ℝ) (x : J) (hx : x ∈ shared j w N ε) : V t x ∈ shared j w N ε := by
  rw [shared_iff s e ε2] at hx ⊢
  rw [← m.add, add_comm, m.add, hx, map_smul]

/-- **There is only one energy operator** for all sectors together. -/
theorem only_one (s : Split j) {V' : ℝ → J →ₗᵢ[ℂ] J} (e : ∀ b, Energy (j b) (law w E₀ (N b)) V) (e' : ∀ b, Energy (j b) (law w E₀ (N b)) V') (t : ℝ) (x : J) : V t x = V' t x := by
  refine closure_minimal (s := (Submodule.span ℂ (⋃ b, Set.range (j b)) : Set J)) (t := {x | V t x = V' t x}) ?_ (isClosed_eq (V t).continuous (V' t).continuous) (s.full x)
  refine Submodule.span_le (p := LinearMap.eqLocus (V t).toLinearMap (V' t).toLinearMap) |>.mpr (Set.iUnion_subset fun b => ?_)
  rintro _ ⟨f, rfl⟩
  -- Both lead the sector into itself, and there they are the same.
  have q := only (own_dense (j := j b)) (own_energy (e b)) (own_energy (e' b)) t (own (j b) f)
  exact congrArg Subtype.val q

/-- **How long there is time in a closed universe with light in all its waves.** The universe is closed and expands evenly, and time is that of clocks made of light. There is any number of sectors, also infinitely many. In the sector `b` the light has the energy `E₀ + N b`, with a whole number `N b`. The size `x i₀` has the number `w i₀ = -1`. There may be further fields that move like light, as in `Lifetime.lifetime`.

    There is exactly one energy operator. After the time `π`, and not earlier, the whole universe is again what it was. This is the whole of its life, from the beginning to the end (`Lifetime.span`). In every state that never changes, almost every question with two or more "yes" states sees time, and its bare readings tell the time in every interval shorter than `π`. No time whatsoever fits the readings of any question in an interval as long as `π`. -/
theorem lifetime [Nonempty B] (s : Split j) (w : I → ℤ) (N : B → ℤ) (E₀ : ℝ) {i₀ : I} (one : w i₀ = 1 ∨ w i₀ = -1) {ε : ℂ} (ε2 : ε * ε = 1) :
    (∃! V : ℝ → J →ₗᵢ[ℂ] J, ∀ b, Energy (j b) (law w E₀ (N b)) V) ∧
    ∀ V : ℝ → J →ₗᵢ[ℂ] J, (∀ b, Energy (j b) (law w E₀ (N b)) V) → ∃ stays : ∀ t, ∀ x ∈ shared j w N ε, V t x ∈ shared j w N ε, ∃ m : Motion (part V (shared j w N ε) stays),
      let V' := part V (shared j w N ε) stays
      Whole V' Real.pi ∧ (∀ t, 0 < t → t < Real.pi → ¬Whole V' t) ∧
      (∀ ψ : Dom V' →ₗ[ℂ] ℂ, ψ ≠ 0 → (∀ t x, ψ (move V' m.add t x) = ψ x) → ∀ k : ℕ, Sure {c : Fin (k + 2) → Dom V' | Time V' (ins V') ψ c ∧ Reads V' (ins V') c Real.pi}) ∧
      ∀ (k : ℕ) (c : Fin k → Dom V') (R : Type) (t : R → ℝ) (a : ℝ), (∀ x, a ≤ x → x ≤ a + Real.pi → ∃ r, t r = x) → ∀ (κ : ℝ) (t' : R → ℝ), ¬Pace.Part (fun x y => ‖asked V' (ins V') c (t x) - asked V' (ins V') c (t y)‖) κ t' := by
  refine ⟨?_, fun V e => ?_⟩
  · obtain ⟨V, V0, Va, Vc, d⟩ := exists_all s (fun b => ruled (pull_cont (fun i => (w i : ℝ)) (E₀ + N b)) fun i => (w i : ℝ)) (fun b => ruled_swap _) fun b f => Kasner.ext fun x => rule_mirror (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) (E₀ + N b)) f.1 x
    have e : ∀ b, Energy (j b) (law w E₀ (N b)) V := fun b => ⟨V0, Va, Vc, fun f g fs hg => by
      have := d b ⟨f, fs⟩
      rwa [show ruled (pull_cont (fun i => (w i : ℝ)) (E₀ + N b)) (fun i => (w i : ℝ)) ⟨f, fs⟩ = g from Kasner.ext fun x => (hg x).symm] at this⟩
    exact ⟨V, e, fun V' e' => funext fun t => LinearIsometry.ext fun x => only_one s e' e t x⟩
  have b := Classical.arbitrary B
  have M : Motion V := ⟨(e b).none, (e b).add, (e b).cont⟩
  have stays := shared_stays s M e ε2
  have m : Motion (part V (shared j w N ε) stays) := Duration.part_motion M stays
  haveI : CompleteSpace (shared j w N ε) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have whole : Whole (part V (shared j w N ε) stays) Real.pi := ⟨_, fun x => Subtype.ext ((shared_iff s e ε2 (x : J)).mp x.2)⟩
  have full := rounds m Real.pi_pos whole
  -- One sector as a universe of its own.
  have q : (ε * half (N b)) * (ε * half (N b)) = 1 := by rw [show (ε * half (N b)) * (ε * half (N b)) = ε * ε * (half (N b) * half (N b)) by ring, ε2, half_two, mul_one]
  have e' := own_energy (e b)
  have d' := own_dense (j := j b)
  obtain ⟨p, hp⟩ := packets (own (j b))
  have up : ∀ x : sector (j b), x ∈ same (own (j b)) w (ε * half (N b)) → (x : J) ∈ shared j w N ε := fun x hx => by
    rw [shared_iff s e ε2]
    have := congrArg Subtype.val ((same_iff d' e' q x).mp hx)
    rw [common_at, show common w E₀ * half (N b) * (ε * half (N b)) = common w E₀ * ε * (half (N b) * half (N b)) by ring, half_two, mul_one] at this
    exact this
  let ι : same (own (j b)) w (ε * half (N b)) →ₗ[ℂ] shared j w N ε :=
    { toFun := fun x => ⟨(x : sector (j b)), up x x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ι := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : shared j w N ε => (z : J)) h))
  have stays' := same_stays d' e' q
  have m' := Duration.part_motion ⟨e'.none, e'.add, e'.cont⟩ stays'
  haveI : CompleteSpace (same (own (j b)) w (ε * half (N b))) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have go : ∀ t x, part V (shared j w N ε) stays t (ι x) = ι (part (part V (sector (j b)) (sector_stays (e b))) (same (own (j b)) w (ε * half (N b))) stays' t x) := fun t x => rfl
  have whole' : Whole (part (part V (sector (j b)) (sector_stays (e b))) (same (own (j b)) w (ε * half (N b))) stays') Real.pi := ⟨_, fun x => Subtype.ext ((same_iff d' e' q (x : sector (j b))).mp x.2)⟩
  have no : ∀ t, 0 < t → t < Real.pi → ¬Whole (part V (shared j w N ε) stays) t := fun t t0 tπ ⟨z, hz⟩ => by
    refine not_yet hp e' d' q one t0 tπ ⟨z, fun x => inj ?_⟩
    rw [map_smul, ← hz, go]
  have big : ¬FiniteDimensional ℂ (shared j w N ε) := fun fd => vast hp e' d' q one (FiniteDimensional.of_injective ι inj)
  obtain ⟨l, l', x, y, hx, hy, x0, y0, l0, l0', ne⟩ := levels hp e' d' q one (rounds m' Real.pi_pos whole')
  have lift : ∀ {l : ℝ} {x}, Level (part (part V (sector (j b)) (sector_stays (e b))) (same (own (j b)) w (ε * half (N b))) stays') l x → Level (part V (shared j w N ε) stays) l (ι x) := fun h t => by rw [go, h t, map_smul]
  exact ⟨stays, m, whole, no, fun ψ ψ0 still k => HowLong.emerges m full big (lift hx) (lift hy) (fun h => x0 (inj (h.trans (map_zero ι).symm))) (fun h => y0 (inj (h.trans (map_zero ι).symm))) l0 l0' ne Real.pi_pos no ψ ψ0 still k,
    fun k c R t a fill κ t' => stops (world m.none m.add m.cont (ψ := 0) fun _ _ => rfl) Real.pi_pos whole c fill κ t'⟩

/-- **The energies must fit together.** The universe has a state that never changes only if the energy that is there when nothing swings and all waves are empty is a whole number. -/
theorem fits (s : Split j) (e : ∀ b, Energy (j b) (law w E₀ (N b)) V) (ε2 : ε * ε = 1) (stays : ∀ t, ∀ x ∈ shared j w N ε, V t x ∈ shared j w N ε) (m : Motion (part V (shared j w N ε) stays))
    (ψ : Dom (part V (shared j w N ε) stays) →ₗ[ℂ] ℂ) (ψ0 : ψ ≠ 0) (still : ∀ t x, ψ (move (part V (shared j w N ε) stays) m.add t x) = ψ x) : ∃ n : ℤ, rest (fun i => (w i : ℝ)) E₀ = n := by
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push_neg at h; exact ψ0 (LinearMap.ext h)
  have a : move (part V (shared j w N ε) stays) m.add Real.pi x = (common w E₀ * ε) • x := Subtype.ext (Subtype.ext ((shared_iff s e ε2 _).mp (x : shared j w N ε).2))
  have b := still Real.pi x
  rw [a, map_smul, smul_eq_mul] at b
  have c : common w E₀ * ε = 1 := mul_right_cancel₀ hx (b.trans (one_mul _).symm)
  have d : phase (2 * Real.pi * rest (fun i => (w i : ℝ)) E₀) = phase 0 := by
    rw [show 2 * Real.pi * rest (fun i => (w i : ℝ)) E₀ = Real.pi * rest (fun i => (w i : ℝ)) E₀ + Real.pi * rest (fun i => (w i : ℝ)) E₀ by ring, phase_add, phase_zero]
    show common w E₀ * common w E₀ = 1
    calc common w E₀ * common w E₀ = common w E₀ * common w E₀ * (ε * ε) := by rw [ε2, mul_one]
      _ = (common w E₀ * ε) * (common w E₀ * ε) := by ring
      _ = 1 := by rw [c, one_mul]
  obtain ⟨n, hn⟩ := phase_eq d
  exact ⟨n, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by rw [← hn, sub_zero])⟩

/-- **There is a state that never changes**, if in one sector the energies add up to zero when nothing swings. -/
theorem still (s : Split j) (e : ∀ b, Energy (j b) (law w E₀ (N b)) V) (i₀ : I) (b : B) (zero : rest (fun i => (w i : ℝ)) (E₀ + N b) = 0)
    (stays : ∀ t, ∀ x ∈ shared j w N (half (N b)), V t x ∈ shared j w N (half (N b))) (m : Motion (part V (shared j w N (half (N b))) stays)) :
    ∃ ψ : Dom (part V (shared j w N (half (N b))) stays) →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move (part V (shared j w N (half (N b))) stays) m.add t x) = ψ x := by
  obtain ⟨p, hp⟩ := packets (j b)
  have sp : ∀ t, spun (fun i => (w i : ℝ)) (0 : I → ℂ) t = 0 := fun t => funext fun i => zero_mul _
  have go : ∀ t, 0 ≤ t → V t (p 0) = p 0 := fun t t0 => by rw [goes (e b) hp 0 t0, zero, mul_zero, phase_zero, one_smul, sp]
  have fix : ∀ t, V t (p 0) = p 0 := fun t => by
    rcases le_total 0 t with h | h
    · exact go t h
    · have := (e b).add t (-t) (p 0)
      rwa [add_neg_cancel, (e b).none, go _ (by linarith), eq_comm] at this
  have p0 : p 0 ≠ 0 := fun h => by
    have := free hp i₀ (κ := Unit) (ζ := fun _ => 0) (fun _ _ _ => rfl) (c := fun _ => 1) (by simp [h]) ()
    exact one_ne_zero this
  have ps : p 0 ∈ shared j w N (half (N b)) := by rw [shared_iff s e (half_two _), fix, ← common_at, zero, mul_zero, phase_zero, one_smul]
  let P : Dom (part V (shared j w N (half (N b))) stays) := ⟨⟨p 0, ps⟩, (level_gen (V := part V (shared j w N (half (N b))) stays) (l := 0) (a := ⟨p 0, ps⟩) fun t => Subtype.ext (by rw [mul_zero, phase_zero, one_smul]; exact fix t)).1⟩
  refine ⟨innerₛₗ ℂ P, fun h => p0 ?_, fun t x => ?_⟩
  · have := LinearMap.congr_fun h P
    exact inner_self_eq_zero.mp (show (⟪p 0, p 0⟫_ℂ) = 0 from this)
  · show ⟪p 0, V t (x : shared j w N (half (N b)))⟫_ℂ = ⟪p 0, ((x : shared j w N (half (N b))) : J)⟫_ℂ
    conv_lhs => rw [← fix t]
    exact (V t).inner_map_map _ _

/-- The energy of light above that of the empty waves, times the size of the universe. The wave `v` holds `n v` quanta. In a round space each wave of light swings a whole number `ω v` of times while light goes round once. -/
def quanta {W : Type*} (ω : W → ℤ) (n : W →₀ ℕ) : ℤ := n.sum fun v m => m * ω v

omit [Fintype I] [DecidableEq I] [CompleteSpace J] in
theorem quanta_load {W : Type*} (ω : W → ℤ) (E₀ : ℝ) (n : W →₀ ℕ) : load (fun v => (ω v : ℝ)) E₀ n = E₀ + quanta ω n := by
  unfold load quanta Finsupp.sum; push_cast; rfl

/-- **A closed universe with light as a quantum field, with all its infinitely many waves.** There is one sector for each way to give the waves numbers of quanta. There is exactly one energy operator, and there is time for exactly one life of the universe, `π`. -/
theorem light {W : Type*} (ω : W → ℤ) (E₀ : ℝ) {j : (W →₀ ℕ) → State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} (s : Split j) (w : I → ℤ) {i₀ : I} (one : w i₀ = 1 ∨ w i₀ = -1) {ε : ℂ} (ε2 : ε * ε = 1) :
    let rule := fun n => rule (fun i => (w i : ℝ)) (pull (fun i => (w i : ℝ)) (load (fun v => (ω v : ℝ)) E₀ n))
    (∃! V : ℝ → J →ₗᵢ[ℂ] J, ∀ n, Energy (j n) (rule n) V) ∧
    ∀ V : ℝ → J →ₗᵢ[ℂ] J, (∀ n, Energy (j n) (rule n) V) → ∃ stays : ∀ t, ∀ x ∈ shared j w (quanta ω) ε, V t x ∈ shared j w (quanta ω) ε, ∃ m : Motion (part V (shared j w (quanta ω) ε) stays),
      let V' := part V (shared j w (quanta ω) ε) stays
      Whole V' Real.pi ∧ (∀ t, 0 < t → t < Real.pi → ¬Whole V' t) ∧
      (∀ ψ : Dom V' →ₗ[ℂ] ℂ, ψ ≠ 0 → (∀ t x, ψ (move V' m.add t x) = ψ x) → ∀ k : ℕ, Sure {c : Fin (k + 2) → Dom V' | Time V' (ins V') ψ c ∧ Reads V' (ins V') c Real.pi}) ∧
      ∀ (k : ℕ) (c : Fin k → Dom V') (R : Type) (t : R → ℝ) (a : ℝ), (∀ x, a ≤ x → x ≤ a + Real.pi → ∃ r, t r = x) → ∀ (κ : ℝ) (t' : R → ℝ), ¬Pace.Part (fun x y => ‖asked V' (ins V') c (t x) - asked V' (ins V') c (t y)‖) κ t' := by
  simp only [quanta_load]
  exact lifetime s w (quanta ω) E₀ one ε2

end many

#print axioms sector_stays
#print axioms shared_iff
#print axioms only_one
#print axioms lifetime
#print axioms fits
#print axioms still
#print axioms light
end Shining
