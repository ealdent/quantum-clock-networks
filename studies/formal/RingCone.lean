import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
In finite dimension the integral of an integrable map into a convex
cone belongs to the cone itself, even when the cone is not closed and
the underlying measure is not finite. A separating functional would
have to vanish almost everywhere. Restriction to the smallest subspace
containing almost all values rules that out.
-/
noncomputable section
namespace RingCone
open MeasureTheory Module

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : Ω → V} {C : Set V}

structure Stable (C : Set V) : Prop where
  zero : 0 ∈ C
  add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  scale : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C

omit [FiniteDimensional ℝ V] in
theorem Stable.convex (c : Stable C) : Convex ℝ C :=
  fun _ hx _ hy _ _ ha hb _ => c.add _ (c.scale _ ha _ hx) _ (c.scale _ hb _ hy)

theorem minimal (f : Ω → V) (μ : Measure Ω) :
    ∃ S : Submodule ℝ V, (∀ᵐ i ∂μ, f i ∈ S) ∧
      ∀ T : Submodule ℝ V, (∀ᵐ i ∂μ, f i ∈ T) → S ≤ T := by
  classical
  let p (n : ℕ) := ∃ S : Submodule ℝ V, finrank ℝ S = n ∧ ∀ᵐ i ∂μ, f i ∈ S
  have ex : ∃ n, p n := ⟨_,⊤,rfl,Filter.Eventually.of_forall fun _ => Submodule.mem_top⟩
  obtain ⟨S,dim,hs⟩ := Nat.find_spec ex
  refine ⟨S,hs,?_⟩
  intro T ht
  have d : finrank ℝ S ≤ finrank ℝ ↥(S ⊓ T) := by
    rw [dim]
    exact Nat.find_min' ex ⟨_,rfl,hs.and ht⟩
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left d)

theorem full (c : Stable C) (hf : Integrable f μ) (values : ∀ᵐ i ∂μ, f i ∈ C)
    (span : ∀ S : Submodule ℝ V, (∀ᵐ i ∂μ, f i ∈ S) → S = ⊤) :
    ∫ i, f i ∂μ ∈ C := by
  haveI := FiniteDimensional.complete ℝ V
  have op : (interior C).Nonempty := by
    rw [c.convex.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0,c.zero⟩]
    exact span _ (values.mono fun _ hi => by simpa using vsub_mem_vectorSpan ℝ hi c.zero)
  by_contra fail
  let m := ∫ i, f i ∂μ
  obtain ⟨L,sep⟩ := geometric_hahn_banach_point_open c.convex.interior isOpen_interior
    (show m ∉ interior C from fun h => fail (interior_subset h))
  have le : C ⊆ {x | L m ≤ L x} := by
    apply subset_closure.trans
    rw [← c.convex.closure_interior_eq_closure_of_nonempty_interior op]
    exact closure_minimal (fun x h => (sep x h).le) (isClosed_le continuous_const L.continuous)
  have sign : L m ≤ 0 := by simpa using (show L m ≤ L 0 from le c.zero)
  have pos (x : V) (hx : x ∈ C) : 0 ≤ L x := by
    by_contra! d
    let t : ℝ := (L m - 1) / L x
    have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) d.le
    have k : L m ≤ L (t • x) := le (c.scale t ht x hx)
    rw [map_smul,smul_eq_mul,show t * L x = _ from div_mul_cancel₀ _ d.ne] at k
    linarith
  have nonneg : 0 ≤ᵐ[μ] (fun i => L (f i)) := values.mono fun _ h => pos _ h
  have z : (∫ i, L (f i) ∂μ) = 0 :=
    le_antisymm ((L.integral_comp_comm hf).le.trans sign) (integral_nonneg_of_ae nonneg)
  have ae := (integral_eq_zero_iff_of_nonneg_ae nonneg (L.integrable_comp hf)).mp z
  have all := span (LinearMap.ker L.toLinearMap) ae
  have eq (x : V) : L x = 0 :=
    show x ∈ LinearMap.ker L.toLinearMap by rw [all]; exact Submodule.mem_top
  obtain ⟨x,hx⟩ := op
  exact (sep x hx).ne ((eq m).trans (eq x).symm)

theorem integral (c : Stable C) (hf : Integrable f μ) (values : ∀ᵐ i ∂μ, f i ∈ C) :
    ∫ i, f i ∂μ ∈ C := by
  haveI := FiniteDimensional.complete ℝ V
  obtain ⟨S,within,least⟩ := minimal f μ
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let P : V →L[ℝ] S := (S.linearProjOfIsCompl T hT).toContinuousLinearMap
  have idP (x : S) : P x = x := Submodule.linearProjOfIsCompl_apply_left hT x
  have fixed : (fun i => (P (f i) : V)) =ᵐ[μ] f :=
    within.mono fun i hi => congrArg Subtype.val (idP ⟨f i,hi⟩)
  let A : Set S := {y | (y : V) ∈ C}
  have ok : Stable A := ⟨c.zero,fun _ u _ v => c.add _ u _ v,fun r hr _ v => c.scale r hr _ v⟩
  have cond : ∀ᵐ i ∂μ, P (f i) ∈ A := (fixed.and values).mono fun _ h =>
    Eq.mpr (congrArg (· ∈ C) h.1) h.2
  have span (G : Submodule ℝ S) (hg : ∀ᵐ i ∂μ, P (f i) ∈ G) : G = ⊤ := by
    have sub := least (G.comap P.toLinearMap) hg
    apply top_unique
    intro x _
    have d : P x ∈ G := sub x.property
    rwa [idP] at d
  have h := full ok (P.integrable_comp hf) cond span
  change S.subtypeL (∫ i, P (f i) ∂μ) ∈ C at h
  rw [← S.subtypeL.integral_comp_comm (P.integrable_comp hf)] at h
  exact integral_congr_ae fixed ▸ h

end RingCone
