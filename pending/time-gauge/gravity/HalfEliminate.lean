import HalfGeneration

/-! # The normal equations determine the functional from its low moments -/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 255000
set_option maxHeartbeats 1160000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

def embedLow (v : Interaction) : ↥(domain Low) →ₗ[ℂ] Space v :=
  Submodule.inclusion (domain_mono fun _ => Or.inl)

def KillsLow (ℓ : State u Λ) : Prop :=
  ∀ {a : L} (ha : Low a) (p : domain Low),
    ℓ (Weight.insert (Or.inl ha : Allowed (effective u Λ) a) (embedLow _ p)) = 0

theorem point_low : KillsLow (point s) := by
  intro a ha p
  rw [point_apply]
  change values s (Weight.insert (Or.inl ha) _) 0 = 0
  rw [values_low s ha]
  rfl

variable {ℓ : State u Λ}

theorem restrict_low (h : KillsLow ℓ) (e : ℓ (start _) = 0) (p : domain Low) :
    ℓ (embedLow _ p) = 0 := by
  refine Weight.induction (fun b => ℓ (embedLow _ b) = 0) e ?_ ?_ ?_ p
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]
  · intro c x hx
    rw [map_smul,map_smul,hx,smul_zero]
  · exact fun _ ha q _ => h ha q

theorem solution_zero (hn : Normal s ℓ) (hl : KillsLow ℓ) (e : ℓ (start _) = 0) : ℓ = 0 := by
  let W := (LinearMap.ker ℓ).map (domain (Allowed (effective u Λ))).subtype
  have low : domain Low ≤ W := by
    intro p hp
    exact ⟨embedLow _ ⟨p,hp⟩,restrict_low hl e ⟨p,hp⟩,rfl⟩
  have norm : ∀ N q, q ∈ domain (Allowed (effective u Λ)) → halfH u Λ N q ∈ W :=
    fun N q hq => ⟨normalOp s N ⟨q,hq⟩,hn N ⟨q,hq⟩,rfl⟩
  apply LinearMap.ext
  intro p
  obtain ⟨q,hq,eq⟩ := generate low norm p.property
  have he : q = p := Subtype.ext eq
  rw [← he]
  exact hq

theorem solution_of_low (hn : Normal s ℓ) (hl : KillsLow ℓ) :
    ℓ = ℓ (start _) • point s := by
  apply sub_eq_zero.mp
  apply solution_zero s
  · intro N p
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hn,(point_joint s).1,smul_zero,sub_zero]
  · intro a h p
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hl h p,point_low s h p,smul_zero,sub_zero]
  · rw [LinearMap.sub_apply,LinearMap.smul_apply,point_one,smul_eq_mul,mul_one,sub_self]

#print axioms point_low
#print axioms restrict_low
#print axioms solution_zero
#print axioms solution_of_low
end ADM.Quantum.Half.Dual
