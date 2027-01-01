import DustFiltration

/-!
# Every strictly filtered raising operator has a basis of H-towers

Choose any basis of the seed complement. The left inverse of H that
kills seeds and the projection onto seeds extract each coefficient
of the iterated family. Spanning uses the filtration, with no finite
dimensionality assumption on any quotient.
-/
noncomputable section
namespace DustEnergy
open Set Module

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable {F : ℕ → Submodule ℂ W} {K : Submodule ℂ W} {I : Type}

namespace Filtration

private def family (H : Module.End ℂ W) (b : Basis I ℂ K) (p : I × ℕ) :=
  (H ^ p.2) (b p.1 : W)

theorem independent (inj : Function.Injective H) (c : IsCompl (LinearMap.range H) K)
    (b : Basis I ℂ K) :
    LinearIndependent ℂ (fun p : I × ℕ => (H ^ p.2) (b p.1 : W)) := by
  classical
  let down : Module.End ℂ W := LinearMap.linearProjOfIsCompl K H inj c
  let take : W →ₗ[ℂ] K := K.linearProjOfIsCompl _ c.symm
  have dH (x : W) : down (H x) = x := LinearMap.linearProjOfIsCompl_apply_left _ _ _ _ x
  have dK (k : K) : down k = 0 := by
    unfold down LinearMap.linearProjOfIsCompl
    rw [LinearMap.comp_apply, Submodule.linearProjOfIsCompl_apply_right]
    exact map_zero _
  have tH (x : W) : take (H x) = 0 :=
    Submodule.linearProjOfIsCompl_apply_right' _ _ ⟨x,rfl⟩
  have tK (k : K) : take k = k := Submodule.linearProjOfIsCompl_apply_left _ _
  have extract (n m : ℕ) (k : K) :
      take ((down ^ n) ((H ^ m) (k : W))) = if n = m then k else 0 := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => simp only [pow_zero, Module.End.one_apply, tK, if_true]
      | succ m => simp only [pow_zero, Module.End.one_apply, pow_succ', Module.End.mul_apply,
          tH, Nat.zero_ne_add_one, if_false]
    | succ n ih =>
      cases m with
      | zero => simp only [pow_zero, Module.End.one_apply, pow_succ, Module.End.mul_apply,
          dK, map_zero, Nat.succ_ne_zero, if_false]
      | succ m =>
        rw [pow_succ down, pow_succ' H, Module.End.mul_apply, Module.End.mul_apply,
          dH, ih]
        simp only [Nat.succ_inj]
  refine linearIndependent_iff'.mpr ?_
  intro s a h p hp
  let test := (b.coord p.1).comp (take.comp (down ^ p.2))
  have delta (q : I × ℕ) :
      test ((H ^ q.2) (b q.1 : W)) = if q = p then (1:ℂ) else 0 := by
    simp only [test, LinearMap.comp_apply, extract]
    by_cases eq : p.2 = q.2
    · simp [eq, Basis.coord_apply, Finsupp.single_apply, Prod.ext_iff]
    · simp [eq, Prod.ext_iff, Ne.symm eq]
  have e := congrArg test h
  rw [map_sum, map_zero] at e
  simpa only [map_smul, delta, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', if_pos hp] using e

theorem spanning (h : Filtration H F) (b : Basis I ℂ (seeds H F)) :
    ⊤ ≤ Submodule.span ℂ (range (fun p : I × ℕ => (H ^ p.2) (b p.1 : W))) := by
  let K := seeds H F
  let S := Submodule.span ℂ (range (family H b))
  have initial : K ≤ S := by
    have incl : ⊤ ≤ S.comap K.subtype := by
      rw [← b.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨(i,0), by simp only [family, pow_zero, Module.End.one_apply]; rfl⟩
    exact fun x hx => incl (show (⟨x,hx⟩ : K) ∈ ⊤ from Submodule.mem_top)
  have closed : S ≤ S.comap H := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i,n⟩,rfl⟩
    exact Submodule.subset_span ⟨(i,n+1), by simp only [family, pow_succ', Module.End.mul_apply]⟩
  exact le_of_eq (h.generate S initial (fun _ hx => closed hx)).symm

/-- The choices are a filtered complement and a Hamel basis of it. -/
def towers (h : Filtration H F) : Towers H :=
  let b := Basis.ofVectorSpace ℂ (seeds H F)
  { Index := Basis.ofVectorSpaceIndex ℂ (seeds H F)
    seed := fun i => (b i : W)
    basis := Basis.mk (independent h.injective h.complement b) (h.spanning b)
    power := fun i n => Basis.mk_apply _ _ (i,n) }

theorem exists_towers (h : Filtration H F) :
    ∃ (I : Type) (s : I → W), LinearIndependent ℂ (fun p : I × ℕ => (H ^ p.2) (s p.1)) ∧
      Submodule.span ℂ (range (fun p : I × ℕ => (H ^ p.2) (s p.1))) = ⊤ := by
  let T := h.towers
  refine ⟨T.Index, T.seed, ?_⟩
  have e : (fun p : T.Index × ℕ => (H ^ p.2) (T.seed p.1)) = ⇑T.basis :=
    funext fun p => (T.power _ _).symm
  rw [e]
  exact ⟨T.basis.linearIndependent, T.basis.span_eq⟩

end Filtration

theorem Towers.step (T : Towers H) (i : T.Index) (n : ℕ) :
    H (T.basis (i,n)) = T.basis (i,n+1) := by
  rw [T.power, T.power, pow_succ', Module.End.mul_apply]

#print axioms Filtration.independent
#print axioms Filtration.spanning
#print axioms Filtration.towers
#print axioms Filtration.exists_towers
#print axioms Towers.step
end DustEnergy
