import Moved
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/- The part of the universe that the questions reach is the product of a clock and a rest. The clock is made of the overlaps and of nothing else. -/
namespace Factor
open Overlap Division TensorProduct

variable {F R J S : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S]

/-- The state of the clock at the reading `s`: the list of its overlaps with all readings. -/
def ket (D : Dial F R J S) (s : R) : R → F := fun r => D.ov r s

/-- The states of the clock are the sums of such lists. -/
def Clock (D : Dial F R J S) : Submodule F (R → F) := Submodule.span F (Set.range (ket D))

/-- The states that are sums of states with a definite reading. -/
def Reached (D : Dial F R J S) : Submodule F J := ⨆ r, LinearMap.range (D.put r)

theorem ket_mem (D : Dial F R J S) (s : R) : ket D s ∈ Clock D := Submodule.subset_span ⟨s, rfl⟩
theorem put_mem (D : Dial F R J S) (s : R) (u : S) : D.put s u ∈ Reached D := Submodule.mem_iSup_of_mem s ⟨u, rfl⟩

/-- A state of the clock and a state of the rest give the history `r ↦ f r • u`. -/
noncomputable def val (D : Dial F R J S) : Clock D ⊗[F] S →ₗ[F] R → S := TensorProduct.lift
  { toFun := fun f => { toFun := fun u r => f.1 r • u, map_add' := fun u v => by ext r; simp, map_smul' := fun a u => by ext r; simp [smul_comm a] }
    map_add' := fun f g => by ext u r; simp [add_smul], map_smul' := fun a f => by ext u r; simp [mul_smul] }

theorem val_tmul (D : Dial F R J S) (f : Clock D) (u : S) (r : R) : val D (f ⊗ₜ u) r = f.1 r • u := rfl

theorem val_injective (D : Dial F R J S) : Function.Injective (val D) := by
  classical
  let b := Module.Basis.ofVectorSpace F S
  let q := TensorProduct.equivFinsuppOfBasisRight (M := Clock D) b
  have line : ∀ x r, val D (q.symm x) r = Finsupp.linearCombination F b (x.mapRange (fun f : Clock D => f.1 r) rfl) := fun x r => by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun k => zero_smul F (b k)]
    simp only [Finsupp.sum, map_sum, Finset.sum_apply, val_tmul]
  have inj : ∀ x y, val D (q.symm x) = val D (q.symm y) → x = y := fun x y h => Finsupp.ext fun k => Subtype.ext (funext fun r => by
    have e := congrFun h r
    rw [line, line] at e
    simpa using DFunLike.congr_fun (b.linearIndependent e) k)
  intro s t h
  have := inj (q s) (q t) (by rwa [q.symm_apply_apply, q.symm_apply_apply])
  exact q.injective this

/-- What all readings show. -/
def seen (D : Dial F R J S) : J →ₗ[F] R → S := LinearMap.pi D.get

theorem ranges (D : Dial F R J S) : LinearMap.range (val D) = (Reached D).map (seen D) := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul f u =>
      obtain ⟨f, hf⟩ := f
      induction hf using Submodule.span_induction with
      | mem f h => obtain ⟨s, rfl⟩ := h; exact ⟨D.put s u, put_mem D s u, by ext r; simp [seen, val_tmul, D.meet, ket]⟩
      | zero => exact (by ext r; simp [val_tmul] : val D ((⟨0, _⟩ : Clock D) ⊗ₜ u) = 0) ▸ Submodule.zero_mem _
      | add f g hf hg a b =>
        have : val D ((⟨f + g, Submodule.add_mem _ hf hg⟩ : Clock D) ⊗ₜ u) = val D ((⟨f, hf⟩ : Clock D) ⊗ₜ u) + val D ((⟨g, hg⟩ : Clock D) ⊗ₜ u) := by ext r; simp [val_tmul, add_smul]
        rw [this]; exact Submodule.add_mem _ a b
      | smul c f hf a =>
        have : val D ((⟨c • f, Submodule.smul_mem _ c hf⟩ : Clock D) ⊗ₜ u) = c • val D ((⟨f, hf⟩ : Clock D) ⊗ₜ u) := by ext r; simp [val_tmul, mul_smul]
        rw [this]; exact Submodule.smul_mem _ c a
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun s => ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨ket D s, ket_mem D s⟩ ⊗ₜ u, by ext r; simp [seen, val_tmul, D.meet, ket]⟩

/-- **The universe is the product of the clock and the rest.** The condition says that no state other than zero is missed by all questions. It holds if the questions are projections in a space with lengths and angles. -/
theorem factor (D : Dial F R J S) (sees : ∀ Ψ ∈ Reached D, (∀ r, D.get r Ψ = 0) → Ψ = 0) : ∃ e : (Clock D ⊗[F] S) ≃ₗ[F] Reached D, ∀ s u, (e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) : J) = D.put s u := by
  have inj : Function.Injective ((seen D).domRestrict (Reached D)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun Ψ h => Subtype.ext (sees Ψ Ψ.2 fun r => congrFun h r)
  have rg : LinearMap.range (val D) = LinearMap.range ((seen D).domRestrict (Reached D)) := by rw [ranges, LinearMap.range_domRestrict]
  let e := (LinearEquiv.ofInjective _ (val_injective D)).trans ((LinearEquiv.ofEq _ _ rg).trans (LinearEquiv.ofInjective _ inj).symm)
  refine ⟨e, fun s u => ?_⟩
  have k : e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) = ⟨D.put s u, put_mem D s u⟩ := by
    apply (LinearEquiv.ofInjective _ inj).injective
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    ext r
    simp [seen, val_tmul, D.meet, ket]
  rw [k]

/-- **The change of the universe is a change of the clock times a change of the rest.** So its generator is an energy of the clock plus an energy of the rest, with no interaction. -/
theorem acts {D : Dial F R J S} {V : J ≃ₗ[F] J} {φ : R ≃ R} (h : Moved.Moves D V φ) (all : ∀ r r', D.Linked r r') [Nonempty R] (e : (Clock D ⊗[F] S) ≃ₗ[F] Reached D)
    (he : ∀ s u, (e (⟨ket D s, ket_mem D s⟩ ⊗ₜ u) : J) = D.put s u) : ∃ (v : Clock D →ₗ[F] Clock D) (w : S ≃ₗ[F] S), ∀ t, V (e t) = e (TensorProduct.map v w.toLinearMap t) := by
  obtain ⟨w, z, z0, k⟩ := Moved.separate h all
  have Vput : ∀ s u, V (D.put s u) = z s • D.put (φ s) (w u) := fun s u => by
    have a := h s (D.put s u)
    simp only [Dial.reads, LinearMap.comp_apply, k, D.meet, map_smul] at a
    have b := congrArg ((D.ov s s)⁻¹ • ·) a
    simp only [smul_smul, inv_mul_cancel₀ (D.real s), one_smul] at b
    rw [b]; congr 1; rw [mul_comm (z s), ← mul_assoc, inv_mul_cancel₀ (D.real s), one_mul]
  by_cases S0 : ∀ u : S, u = 0
  · refine ⟨0, w, fun t => ?_⟩
    have : t = 0 := by
      induction t with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul f u => rw [S0 u, tmul_zero]
    rw [this]; simp
  push_neg at S0
  obtain ⟨u₀, hu⟩ := S0
  have ov : ∀ r s, D.ov (φ r) (φ s) * z s = z r * D.ov r s := fun r s => by
    have a := k r (D.put s u₀)
    rw [Vput, map_smul, D.meet, D.meet, map_smul, smul_smul, smul_smul, mul_comm] at a
    exact smul_left_injective F (fun q => hu (w.injective (by rw [map_zero]; exact q))) a
  let v' : (R → F) →ₗ[F] R → F := { toFun := fun f r => z (φ.symm r) * f (φ.symm r), map_add' := fun f g => by ext r; simp [mul_add], map_smul' := fun a f => by ext r; simp [mul_left_comm] }
  have v'k : ∀ s, v' (ket D s) = z s • ket D (φ s) := fun s => by
    ext r
    have := ov (φ.symm r) s
    simp only [Equiv.apply_symm_apply] at this
    simp only [v', ket, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [← this, mul_comm]
  have mem : ∀ f ∈ Clock D, v' f ∈ Clock D := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f h => obtain ⟨s, rfl⟩ := h; rw [v'k]; exact Submodule.smul_mem _ _ (ket_mem D _)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul c f _ a => rw [map_smul]; exact Submodule.smul_mem _ c a
  refine ⟨v'.restrict mem, w, fun t => ?_⟩
  have key : V.toLinearMap ∘ₗ (Reached D).subtype ∘ₗ e.toLinearMap = (Reached D).subtype ∘ₗ e.toLinearMap ∘ₗ TensorProduct.map (v'.restrict mem) w.toLinearMap := by
    apply TensorProduct.ext'
    rintro ⟨f, hf⟩ u
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨s, rfl⟩ := h
      have q : (v'.restrict mem) ⟨ket D s, ket_mem D s⟩ = z s • ⟨ket D (φ s), ket_mem D (φ s)⟩ := Subtype.ext (v'k s)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply, TensorProduct.map_tmul]
      rw [he, Vput, q, ← TensorProduct.smul_tmul', map_smul, Submodule.coe_smul, he]
    | zero => rw [show (⟨0, _⟩ : Clock D) = 0 from rfl]; simp
    | add f g hf hg a b => rw [show (⟨f + g, _⟩ : Clock D) = ⟨f, hf⟩ + ⟨g, hg⟩ from rfl, TensorProduct.add_tmul, map_add, map_add, a, b]
    | smul c f hf a => rw [show (⟨c • f, _⟩ : Clock D) = c • ⟨f, hf⟩ from rfl, ← TensorProduct.smul_tmul', map_smul, map_smul, a]
  exact LinearMap.congr_fun key t

#print axioms val_injective
#print axioms factor
#print axioms acts
end Factor
