import Unlikely
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **The share of all divisions that show a time.** The universe has finitely many levels. All changes of description that commute with the movement of the whole are taken together. They are exactly the changes that keep the energy operator, and they form a compact group. Such a group has an average that prefers no element, the measure of Haar. With this average, the share of the divisions in which the clocks agree with `ε` or more is at most `1 / (ε N)`. -/
namespace Evenhanded
open scoped InnerProductSpace ComplexConjugate
open Accord OneTime Mostly Retold Unlikely MeasureTheory ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]

instance : IsTopologicalGroup (unitary (V →L[ℂ] V)) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

/-- All unitary changes of description that commute with the movement of the whole. -/
def changes (go : ℝ → V →ₗᵢ[ℂ] V) : Subgroup (unitary (V →L[ℂ] V)) where
  carrier := {W | ∀ t v, (W : V →L[ℂ] V) (go t v) = go t ((W : V →L[ℂ] V) v)}
  mul_mem' {W U} hW hU t v := by
    show (W : V →L[ℂ] V) ((U : V →L[ℂ] V) (go t v)) = go t ((W : V →L[ℂ] V) ((U : V →L[ℂ] V) v))
    rw [hU, hW]
  one_mem' _ _ := rfl
  inv_mem' {W} hW t v := by
    have l : ∀ x, ((W⁻¹ : unitary (V →L[ℂ] V)) : V →L[ℂ] V) ((W : V →L[ℂ] V) x) = x := fun x => congrArg (fun T : unitary (V →L[ℂ] V) => (T : V →L[ℂ] V) x) (inv_mul_cancel W)
    have r : ∀ x, (W : V →L[ℂ] V) (((W⁻¹ : unitary (V →L[ℂ] V)) : V →L[ℂ] V) x) = x := fun x => congrArg (fun T : unitary (V →L[ℂ] V) => (T : V →L[ℂ] V) x) (mul_inv_cancel W)
    conv_lhs => rw [← r v, ← hW, l]

variable (go : ℝ → V →ₗᵢ[ℂ] V)

/-- The change of description as a map of the states. -/
noncomputable def act : changes go →* (V ≃ₗᵢ[ℂ] V) := (unitary.linearIsometryEquiv (𝕜 := ℂ) (H := V)).toMonoidHom.comp (changes go).subtype

omit [FiniteDimensional ℂ V] in
theorem act_apply (W : changes go) (v : V) : act go W v = ((W : unitary (V →L[ℂ] V)) : V →L[ℂ] V) v := rfl

omit [FiniteDimensional ℂ V] in
theorem act_law (W : changes go) (t : ℝ) (v : V) : act go W (go t v) = go t (act go W v) := W.2 t v

omit [FiniteDimensional ℂ V] in
/-- Every change of description that commutes with the movement is in the group. -/
theorem all (W : V ≃ₗᵢ[ℂ] V) (h : ∀ t v, W (go t v) = go t (W v)) : ∃ g : changes go, act go g = W :=
  ⟨⟨(unitary.linearIsometryEquiv (𝕜 := ℂ) (H := V)).symm W, h⟩, (unitary.linearIsometryEquiv (𝕜 := ℂ) (H := V)).apply_symm_apply W⟩

omit [FiniteDimensional ℂ V] in
theorem changes_closed : IsClosed (Subtype.val '' (changes go : Set (unitary (V →L[ℂ] V)))) := by
  have : Subtype.val '' (changes go : Set (unitary (V →L[ℂ] V))) = {T : V →L[ℂ] V | star T * T = 1} ∩ {T | T * star T = 1} ∩ ⋂ t, ⋂ v, {T | T (go t v) = go t (T v)} := by
    ext T
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨⟨unitary.star_mul_self_of_mem W.2, unitary.mul_star_self_of_mem W.2⟩, hW⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨T, unitary.mem_iff.mpr ⟨h1, h2⟩⟩, h3, rfl⟩
  rw [this]
  refine ((isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter (isClosed_eq (continuous_id.mul continuous_star) continuous_const)).inter (isClosed_iInter fun t => isClosed_iInter fun v => ?_)
  exact isClosed_eq (ContinuousLinearMap.apply ℂ V (go t v)).continuous ((go t).continuous.comp (ContinuousLinearMap.apply ℂ V v).continuous)

/-- In a universe with finitely many levels the changes of description form a compact group. -/
instance : CompactSpace (changes go) := by
  haveI : ProperSpace (V →L[ℂ] V) := FiniteDimensional.proper ℂ _
  have c : IsCompact (Subtype.val '' (changes go : Set (unitary (V →L[ℂ] V)))) := by
    refine Metric.isCompact_of_isClosed_isBounded (changes_closed go) ((Metric.isBounded_closedBall (x := (0 : V →L[ℂ] V)) (r := 1)).subset ?_)
    rintro _ ⟨W, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact ((unitary.linearIsometryEquiv (𝕜 := ℂ) (H := V) W).norm_map v).le
  have d : IsCompact (changes go : Set (unitary (V →L[ℂ] V))) := Topology.IsInducing.subtypeVal.isCompact_iff.mpr c
  exact isCompact_iff_compactSpace.mp d

instance : MeasurableSpace (changes go) := borel _
instance : BorelSpace (changes go) := ⟨rfl⟩

/-- The average over all changes of description that prefers none of them. -/
noncomputable def even : Measure (changes go) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (even go) := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (changes go)))
  simpa [even] using this⟩

instance : (even go).IsMulLeftInvariant := by unfold even; infer_instance

/-- **There is only one average that prefers no change of description.** -/
theorem only_even (μ : Measure (changes go)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = even go := by
  haveI : ProperSpace (V →L[ℂ] V) := FiniteDimensional.proper ℂ _
  haveI : SecondCountableTopology (V →L[ℂ] V) := secondCountable_of_proper
  have := Measure.haarMeasure_unique μ (⊤ : TopologicalSpace.PositiveCompacts (changes go))
  rw [this, even]
  simp

/-- The states with the same total energy as `Ψ`. -/
def level (Ψ : V) : Submodule ℂ V where
  carrier := {v | ∀ t (p : ℂ), go t Ψ = p • Ψ → go t v = p • v}
  zero_mem' t p _ := by rw [map_zero, smul_zero]
  add_mem' {v w} hv hw t p hp := by rw [map_add, hv t p hp, hw t p hp, smul_add]
  smul_mem' c v hv t p hp := by rw [map_smul, hv t p hp, smul_comm]

variable {go} {Ψ : V} {ι : Type*} [Fintype ι] {a : ι → V →L[ℂ] V}

omit [FiniteDimensional ℂ V] in
/-- How well the clocks agree depends continuously on the division. -/
theorem smooth (a : ι → V →L[ℂ] V) (Ψ : V) : Continuous fun g : changes go => accord (moved (act go g) a) Ψ := by
  have e : ∀ g : changes go, accord (moved (act go g) a) Ψ = ‖mean a ((((g⁻¹ : changes go) : unitary (V →L[ℂ] V)) : V →L[ℂ] V) Ψ)‖ ^ 2 := fun g => by
    rw [moved_accord, ← mean_sq, ← act_apply, map_inv]
    rfl
  simp only [e]
  refine ((mean a).continuous.comp ?_).norm.pow 2
  exact (ContinuousLinearMap.apply ℂ V Ψ).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_inv))

/-- **In most divisions of one and the same universe there is no time.** The universe has finitely many levels, its energy and its state are fixed, and the state never changes. One division into `N` clocks is given, in which every clock keeps its own energy. Every unitary map that commutes with the movement makes another division from it, with the same energy operator and with clocks of the same kind. Average over all of these maps with the measure of Haar, the only average that prefers none of them (`only_even`).

* The pairs of clocks agree with at most `1 / N` on average.
* The share of the divisions in which they agree with `ε` or more is at most `1 / (ε N)`. -/
theorem share (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (ha : ∀ i, ‖a i‖ ≤ 1) (keep : Keeps (level go Ψ) a) :
    ∫ g, accord (moved (act go g) a) Ψ ∂(even go) ≤ 1 / Fintype.card ι ∧ ∀ ε : ℝ, 0 < ε → (even go).real {g | ε ≤ accord (moved (act go g) a) Ψ} ≤ 1 / (ε * Fintype.card ι) := by
  have mem : Ψ ∈ level go Ψ := fun _ _ h => h
  haveI : Nontrivial (level go Ψ) := ⟨⟨⟨Ψ, mem⟩, 0, fun h => by
    have : Ψ = 0 := congrArg Subtype.val h
    rw [this, norm_zero] at one
    exact zero_ne_one one⟩⟩
  let b := stdOrthonormalBasis ℂ (level go Ψ)
  haveI : Nonempty (Fin (Module.finrank ℂ (level go Ψ))) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hρ : ∀ (g : changes go) v, act go g v ∈ level go Ψ ↔ v ∈ level go Ψ := fun g v => by
    constructor
    · intro h t p hp
      apply (act go g).injective
      rw [act_law, h t p hp, map_smul]
    · intro h t p hp
      rw [← act_law, h t p hp, map_smul]
  have enough : ∀ k, ∃ g : changes go, act go g (b k : V) = Ψ := fun k => by
    obtain ⟨W, w1, w2⟩ := reach (go := go) one (b.orthonormal.1 k) fun t => by
      obtain ⟨p, hp⟩ := rest t
      exact ⟨p, hp, (b k).2 t p hp⟩
    obtain ⟨g, rfl⟩ := all go W w1
    exact ⟨g, w2⟩
  exact ⟨usual ha keep b one (act go) hρ enough (smooth a Ψ).measurable, fun ε hε => unlikely ha keep b one (act go) hρ enough (smooth a Ψ).measurable hε⟩

#print axioms act_apply
#print axioms act_law
#print axioms all
#print axioms changes_closed
#print axioms only_even
#print axioms smooth
#print axioms share
end Evenhanded
