import JetStatesClassification

/-!
# The kernel of the symbol consists exactly of permutation differences

The proof is algebraic. A quotient in which all word permutations agree
carries commuting normal operators, hence represents the actual cylinder
polynomials by finite Taylor substitution.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1180000

variable (u : Interaction) (Λ : ℝ)

/-- Finite linear combinations only. -/
def defects : Submodule ℂ (Cyclic u Λ) :=
  Submodule.span ℂ {p | ∃ xs ys, xs.Perm ys ∧ p = cyclicWord u Λ xs - cyclicWord u Λ ys}

theorem perm_mem {xs ys : List R} (h : xs.Perm ys) :
    cyclicWord u Λ xs - cyclicWord u Λ ys ∈ defects u Λ :=
  Submodule.subset_span ⟨xs,ys,h,rfl⟩

theorem defects_le {E : Type*} [AddCommGroup E] [Module ℂ E] (J : Cyclic u Λ →ₗ[ℂ] E)
    (h : ∀ {xs ys : List R}, xs.Perm ys → J (cyclicWord u Λ xs) = J (cyclicWord u Λ ys)) :
    defects u Λ ≤ LinearMap.ker J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨xs,ys,he,rfl⟩
  change J (cyclicWord u Λ xs - cyclicWord u Λ ys) = 0
  rw [map_sub J (cyclicWord u Λ xs) (cyclicWord u Λ ys),h he,sub_self]

theorem mon_perm {xs ys : List R} (h : xs.Perm ys) : mon xs = mon ys := by
  induction h with
  | nil => rfl
  | cons f _ ih => rw [mon,mon,ih]
  | swap f g fs => rw [mon,mon,mon,mon,mul_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

theorem defects_normal (f : R) {p : Cyclic u Λ} (hp : p ∈ defects u Λ) :
    Hcyc u Λ f p ∈ defects u Λ := by
  unfold defects at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨xs,ys,h,rfl⟩ := hp
    rw [map_sub (Hcyc u Λ f) (cyclicWord u Λ xs) (cyclicWord u Λ ys)]
    exact perm_mem u Λ (h.cons f)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul c p _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

theorem defects_comm (f g : R) (p : Cyclic u Λ) :
    Hcyc u Λ f (Hcyc u Λ g p) - Hcyc u Λ g (Hcyc u Λ f p) ∈ defects u Λ := by
  induction p using cyclic_induction u Λ with
  | h0 => simp only [map_zero,sub_self (0:Cyclic u Λ)]; exact Submodule.zero_mem _
  | hadd p q ih ik =>
    simp only [map_add]
    rw [add_sub_add_comm (Hcyc u Λ f (Hcyc u Λ g p)) (Hcyc u Λ f (Hcyc u Λ g q))
      (Hcyc u Λ g (Hcyc u Λ f p)) (Hcyc u Λ g (Hcyc u Λ f q))]
    exact Submodule.add_mem _ ih ik
  | hsmul c p ih =>
    simp only [map_smul]
    rw [← smul_sub c (Hcyc u Λ f (Hcyc u Λ g p)) (Hcyc u Λ g (Hcyc u Λ f p))]
    exact Submodule.smul_mem _ c ih
  | hword xs => exact perm_mem u Λ (List.Perm.swap g f xs)

theorem structure_defect (f g : R) (p : Cyclic u Λ) : Scyc u Λ f g p ∈ defects u Λ := by
  have e : Scyc u Λ f g p = (-Complex.I) •
      (Hcyc u Λ f (Hcyc u Λ g p) - Hcyc u Λ g (Hcyc u Λ f p)) :=
    Subtype.ext (structure_eq u Λ f g p.val)
  rw [e]
  exact Submodule.smul_mem _ _ (defects_comm u Λ f g p)

#print axioms defects_le
#print axioms mon_perm
#print axioms defects_normal
#print axioms defects_comm
#print axioms structure_defect
end ADM.Quantum.JetStates
