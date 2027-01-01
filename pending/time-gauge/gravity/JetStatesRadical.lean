import JetStatesPerm

/-! # The maximal commuting quotient and the common null space -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1280000

variable (u : Interaction) (Λ : ℝ)

private theorem test_kernel {V : Type} [AddCommMonoid V] [Module ℂ V]
    (S W : Submodule ℂ V) (h : ∀ (E : Type) [AddCommGroup E] [Module ℂ E]
      (T : V →ₗ[ℂ] E), Function.Surjective T → LinearMap.ker T = W → S ≤ W) : S ≤ W := by
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  exact h _ W.mkQ W.mkQ_surjective W.ker_mkQ

theorem universal (W : Submodule ℂ (Cyclic u Λ))
    (hn : ∀ f p, p ∈ W → Hcyc u Λ f p ∈ W)
    (hc : ∀ f g p, Hcyc u Λ f (Hcyc u Λ g p) - Hcyc u Λ g (Hcyc u Λ f p) ∈ W) :
    LinearMap.ker (symbol u Λ) ≤ W := by
  refine test_kernel (V:=Cyclic u Λ) (LinearMap.ker (symbol u Λ)) W ?_
  intro E _ _ T ht hker
  obtain ⟨s,hs⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  let A (f : R) := T.comp ((Hcyc u Λ f).comp s)
  have act (f : R) (p : Cyclic u Λ) : A f (T p) = T (Hcyc u Λ f p) := by
    have e : T (s (T p)) = T p := LinearMap.congr_fun hs (T p)
    have hw : s (T p) - p ∈ W := by
      rw [← hker,LinearMap.mem_ker,map_sub T (s (T p)) p,e,sub_self]
    have q := hn f _ hw
    rw [← hker,LinearMap.mem_ker,map_sub (Hcyc u Λ f) (s (T p)) p,
      map_sub T (Hcyc u Λ f (s (T p))) (Hcyc u Λ f p),sub_eq_zero] at q
    exact q
  let M : Model E := {
    A := A
    unit := T (cyclicUnit u Λ)
    add := by
      intro f g x
      obtain ⟨p,rfl⟩ := ht x
      have e : Hcyc u Λ (f+g) p = Hcyc u Λ f p + Hcyc u Λ g p :=
        Subtype.ext (LinearMap.congr_fun (Half.halfH_add u Λ f g) p.val)
      rw [act,act,act,e,map_add]
    scale := by
      intro c f x
      obtain ⟨p,rfl⟩ := ht x
      have e : Hcyc u Λ (c • f) p = (c:ℂ) • Hcyc u Λ f p := by
        apply Subtype.ext
        change Half.halfH u Λ (c • f) p.val = (c:ℂ) • Half.halfH u Λ f p.val
        rw [Half.halfH_smul,LinearMap.smul_apply]
        apply Subtype.ext
        funext z
        exact (Complex.coe_smul c ((Half.halfH u Λ f p.val).val z)).symm
      rw [act,act,e,map_smul]
    commute := by
      intro f g x
      obtain ⟨p,rfl⟩ := ht x
      rw [act,act,act,act]
      have e := hc f g p
      rw [← hker] at e
      rwa [LinearMap.mem_ker,map_sub T (Hcyc u Λ f (Hcyc u Λ g p))
        (Hcyc u Λ g (Hcyc u Λ f p)),sub_eq_zero] at e }
  have read (p : Cyclic u Λ) : T p = M.apply (symbol u Λ p) := by
    induction p using cyclic_induction u Λ with
    | h0 => rw [map_zero,map_zero,map_zero]
    | hadd p q ih ik => rw [map_add,map_add,map_add,ih,ik]
    | hsmul c p ih => rw [map_smul,map_smul,map_smul,ih]
    | hword xs =>
      induction xs with
      | nil => rw [cyclicWord_nil,symbol_unit,M.apply_one]
      | cons f fs ih =>
        rw [cyclicWord_cons,symbol_normal,M.apply_field,← ih]
        exact (act _ _).symm
  intro p hp
  rw [LinearMap.mem_ker] at hp
  have hz : p ∈ LinearMap.ker T := by rw [LinearMap.mem_ker,read,hp,map_zero]
  rwa [hker] at hz

theorem defects_eq : defects u Λ = LinearMap.ker (symbol u Λ) := by
  refine le_antisymm (defects_le u Λ _ ?_) (universal u Λ _ (fun f _ =>
    defects_normal u Λ f) (defects_comm u Λ))
  intro xs ys h
  rw [symbol_word,symbol_word,mon_perm h]

/-- The quotient itself, on the original cyclic subspace. -/
def quotient :=
  (Submodule.quotEquivOfEq _ _ (defects_eq u Λ)).trans
    (LinearMap.quotKerEquivOfSurjective (M:=Cyclic u Λ) (R:=ℂ) (M₂:=P)
      (symbol u Λ) (symbol_onto u Λ))

theorem quotient_mk (p : Cyclic u Λ) :
    quotient u Λ (Submodule.Quotient.mk p) = symbol u Λ p := rfl

theorem drops {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Cyclic u Λ →ₗ[ℂ] E} (h : Core u Λ J) :
    LinearMap.ker (symbol u Λ) ≤ LinearMap.ker J := by
  rw [← defects_eq]
  exact defects_le u Λ J h.perm

theorem minimal (W : Submodule ℂ (Cyclic u Λ))
    (hn : ∀ f p, p ∈ W → Hcyc u Λ f p ∈ W)
    (hs : ∀ f g p, Scyc u Λ f g p ∈ W) : defects u Λ ≤ W := by
  rw [defects_eq]
  apply universal u Λ W hn
  intro f g p
  have t := W.smul_mem Complex.I (hs f g p)
  have e : Scyc u Λ f g p = (-Complex.I) •
      (Hcyc u Λ f (Hcyc u Λ g p) - Hcyc u Λ g (Hcyc u Λ f p)) :=
    Subtype.ext (structure_eq u Λ f g p.val)
  rwa [e,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] at t

#print axioms universal
#print axioms defects_eq
#print axioms quotient_mk
#print axioms drops
#print axioms minimal
end ADM.Quantum.JetStates
