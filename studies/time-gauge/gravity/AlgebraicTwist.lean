import AlgebraicAxis

/-! # Scalar commutator defects and scalar weights on the dual

A scalar multiple of the identity in each shift relation cannot repair
the absence of algebraic states. No linearity of the scalar in either
lapse is used. -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ FieldTest
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

theorem common_zero (B : R) (hb : 0 < avg (B^2)) (l : Wave →ₗ[ℂ] Y)
    (p : Wave) (hp : Free B p)
    (h : ∀ f, S B (B*f) p = 0 → ∃ c : ℂ, ∀ q, l (S B (B*f) q) = c • l q) :
    l p = 0 := by
  by_contra hn
  have a (f : R) (hf : S B (B*f) p = 0) (q : Wave) : S B (B*f) q ∈ LinearMap.ker l := by
    obtain ⟨c,e⟩ := h f hf
    have k := e p
    rw [hf,map_zero] at k
    have z := (smul_eq_zero.mp k.symm).resolve_right hn
    rw [LinearMap.mem_ker,e,z,zero_smul]
  exact hn (free_mem B p hp hb (LinearMap.ker l) (a _ hp.1) (a _ hp.2))

theorem no_twisted_dual (l : Wave →ₗ[ℂ] Y)
    (h : ∀ N M, ∃ c : ℂ, ∀ q, l (S N M q) = c • l q) : l = 0 := by
  apply LinearMap.ext
  intro p
  exact exhaust (LinearMap.ker l) (fun B hb q hq =>
    common_zero B hb l q hq.free (fun _ _ => h _ _)) p

theorem no_twisted_form {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)
    (h : ∀ N M p, S N M p = 0 → ∃ c : ℂ, ∀ r, F p (S N M r) = c • F p r) : F = 0 := by
  apply simultaneous F
  intro B hb p q hp hq
  apply common_zero B hb (F p) q hq.free
  intro f _
  exact h _ _ p (hp (deform B (B*f)) (fun _ hs => support_shift hs f))

variable (A : R → Module.End ℂ Wave)
def Central := ∀ N M, ∃ w : ℂ, ∀ p,
    br (A N) (A M) p = Complex.I • S N M p + w • p

variable {A}

private theorem solve_for_target {l : Wave →ₗ[ℂ] Y} {N M : R} {w d : ℂ}
    (h : ∀ q, Complex.I • l (S N M q) + w • l q = d • l q) :
    ∃ c : ℂ, ∀ q, l (S N M q) = c • l q := by
  refine ⟨Complex.I⁻¹ * (d-w),?_⟩
  intro q
  rw [mul_smul,sub_smul,← eq_sub_iff_add_eq.mpr (h q),inv_smul_smul₀ Complex.I_ne_zero]

theorem Central.dual (h : Central A) (l : Wave →ₗ[ℂ] Y)
    (he : ∀ N, ∃ c : ℂ, ∀ q, l (A N q) = c • l q) : l = 0 := by
  apply no_twisted_dual
  intro N M
  obtain ⟨w,hw⟩ := h N M
  obtain ⟨c,hc⟩ := he N
  obtain ⟨d,hd⟩ := he M
  apply solve_for_target (w := w) (d := 0)
  intro q
  have e := congrArg l (hw q)
  rw [br_apply,map_sub,hc,hd,hd,hc,smul_comm,sub_self,map_add,map_smul,map_smul] at e
  rw [zero_smul]
  exact e.symm

theorem Central.adjoint {C : R → Module.End ℂ Wave}
    (ha : Central A) (hc : Central C)
    {σ : ℂ →+* ℂ} (F : Wave →ₛₗ[σ] Wave →ₗ[ℂ] ℂ)
    (hs : ∀ N p q, F (A N p) q = F p (C N q)) : F = 0 := by
  apply no_twisted_form
  intro N M p hp
  obtain ⟨v,ev⟩ := ha N M
  obtain ⟨w,ew⟩ := hc N M
  have b : br (A M) (A N) p = (-v) • p := by
    have e := ev p
    rw [br_apply,hp,smul_zero,zero_add] at e
    have k : (-v) • p = -(v • p) := by
      apply Subtype.ext
      funext z
      exact neg_mul v (p.val z)
    rw [br_apply,k,← e,neg_sub]
  apply solve_for_target (w := w) (d := σ (-v))
  intro q
  have e : F p (br (C N) (C M) q) = F (br (A M) (A N) p) q := by
    rw [br_apply,map_sub,← hs,← hs,← hs,← hs,br_apply,map_sub,LinearMap.sub_apply]
  rwa [ew,b,map_add,map_smul,map_smul,map_smulₛₗ,LinearMap.smul_apply] at e

#print axioms common_zero
#print axioms no_twisted_dual
#print axioms no_twisted_form
#print axioms Central.dual
#print axioms Central.adjoint
end ADM.Quantum.Algebraic
