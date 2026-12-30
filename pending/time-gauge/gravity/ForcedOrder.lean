import ForcedAlgebra
import WeightOrderSquares

/-! # Tests of the normal eigen-equation for a pointwise-positive functional

The extension off W is book-keeping. No constraint or positivity
condition is imposed outside W, and every linear functional on W extends. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight OrderTest
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

def RealWave (p : Wave) := ∀ z, ∃ r : ℝ, p.val z = (r:ℂ)
def PositiveWave (p : Wave) := ∀ z, Nonneg (p.val z)

def Ordered (W : Submodule ℂ Wave) (ℓ : Wave →ₗ[ℂ] ℂ) :=
  ∀ {p : Wave}, p ∈ W → PositiveWave p → Nonneg (ℓ p)

def EigenTest (W : Submodule ℂ Wave) (ℓ : Wave →ₗ[ℂ] ℂ)
    (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) :=
  ∀ {p : Wave}, p ∈ W → ℓ (H u Λ N p) = c * ℓ p

structure Closed (W : Submodule ℂ Wave) (u : Interaction) (Λ : ℝ) (N : R) : Prop where
  one : seed ∈ W
  product : ∀ {p q : Wave}, p ∈ W → q ∈ W → waveMul p q ∈ W
  normal : ∀ {p : Wave}, p ∈ W → H u Λ N p ∈ W

def defect (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) (p : Wave) : Wave :=
  H u Λ N p - c • p

def adjointTest (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) : Wave :=
  atom (normal u Λ N).U - conj c • seed

variable {W : Submodule ℂ Wave} {ℓ : Wave →ₗ[ℂ] ℂ} {p : Wave}
  {u : Interaction} {Λ : ℝ} {N : R} {c : ℂ}

theorem Core.closed (h : Core u Λ W) : Closed W u Λ 1 :=
  ⟨h.one,h.product,h.normal 1 (Or.inl rfl)⟩

theorem nonneg_re {z : ℂ} (h : Nonneg z) : 0 ≤ z.re := by
  obtain ⟨r,hr,rfl⟩ := h
  exact hr

theorem zero_im {z : ℂ} (h : Nonneg z) : z.im = 0 := by
  obtain ⟨r,_,rfl⟩ := h
  rfl

theorem real_square (hp : RealWave p) : PositiveWave (waveMul p p) := by
  intro z
  obtain ⟨r,hr⟩ := hp z
  exact ⟨r^2,sq_nonneg _,by rw [waveMul_apply,hr,Complex.ofReal_pow,pow_two]⟩

theorem Ordered.real (o : Ordered W ℓ) (h : Closed W u Λ N) (hp : p ∈ W)
    (hr : RealWave p) : (ℓ p).im = 0 := by
  have a : PositiveWave (waveMul p p + p + seed) := by
    intro z
    obtain ⟨r,er⟩ := hr z
    refine ⟨r*r+r+1,by nlinarith [sq_nonneg (r+1/2)],?_⟩
    simp [waveMul_apply,er,seed_apply]
  have e := zero_im (o (W.add_mem (W.add_mem (h.product hp hp) hp) h.one) a)
  have b := zero_im (o (h.product hp hp) (real_square hr))
  have d := zero_im (o h.one fun z => ⟨1,zero_le_one,by simp [seed_apply]⟩)
  simpa only [map_add,Complex.add_im,b,d,zero_add,add_zero] using e

theorem Closed.potential (h : Closed W u Λ N) :
    atom (Quantum.normal u Λ N).U ∈ W := by
  have e := h.normal h.one
  rwa [H_base,LinearMap.add_apply,gravK_seed,zero_add,mult_seed] at e

theorem Closed.kinetic (h : Closed W u Λ N) (hp : p ∈ W) : gravK N p ∈ W := by
  have e := W.sub_mem (h.normal hp) (h.product h.potential hp)
  rwa [H_base,LinearMap.add_apply,waveMul_atom,add_sub_cancel_right] at e

theorem Closed.defect_mem (h : Closed W u Λ N) (c : ℂ) (hp : p ∈ W) :
    defect u Λ N c p ∈ W := W.sub_mem (h.normal hp) (W.smul_mem _ hp)

theorem Closed.adjoint_mem (h : Closed W u Λ N) (c : ℂ) :
    adjointTest u Λ N c ∈ W := W.sub_mem h.potential (W.smul_mem _ h.one)

theorem EigenTest.vanish (h : EigenTest W ℓ u Λ N c) (hp : p ∈ W) :
    ℓ (defect u Λ N c p) = 0 := by
  rw [defect,map_sub,h hp,map_smul,smul_eq_mul,sub_self]

#print axioms Ordered.real
#print axioms Closed.potential
#print axioms Closed.kinetic
#print axioms Closed.adjoint_mem
#print axioms EigenTest.vanish
end ADM.Quantum.Forced
