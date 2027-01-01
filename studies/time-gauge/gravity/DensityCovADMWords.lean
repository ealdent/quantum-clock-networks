import DensityCovADMBase

/-! # Selection rules and repeated normal transitions

A normal generator which respects the null space acts on the quotient.
At weight one every normal word on an invariant state reduces there
to the constant-smearing word of the same length. At all weights
except one the single transition is orthogonal to invariant states.
-/
noncomputable section
namespace ADM.Quantum.DensityCov.System
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W : Submodule ℂ V} {J : V →ₗ[ℂ] E} {p q : V} {w : ℝ} {A : System w V}

local instance targetReal : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- In the half-weight case the nonzero transitions leave the invariant subspace.
For this statement no symmetry between the transitions themselves is needed. -/
theorem orthogonal (hw : w ≠ 1) (hn : ∀ i h f, J (A.normal f (A.spatial i h p)) = 0)
    (hq : ∀ i h, J (A.spatial i h q) = 0)
    (hs : ∀ i h g, ⟪J (A.spatial i h q),J (A.normal g p)⟫_ℂ =
      ⟪J q,J (A.spatial i h (A.normal g p))⟫_ℂ) (f : R) :
    ⟪J q,J (A.normal f p)⟫_ℂ = 0 := by
  have hzero (h g : R) : ⟪J q,J (A.normal (ρ w 0 h g) p)⟫_ℂ = 0 := by
    have e := hs 0 h g
    rw [hq,inner_zero_left,A.response J p hn,inner_smul_right] at e
    exact (mul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero
  have e := congrArg (fun a => ⟪J q,A.transition J p a⟫_ℂ) (rho_pair w 0 f)
  simp only [map_sub,inner_sub_right,transition_apply,hzero,sub_zero] at e
  rw [A.scale,map_smul,inner_smul_right] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hw.symm))

/-- Products act from the right, so the last smearing acts first. -/
def word (A : System w V) (p : V) : List R → V
  | [] => p
  | f :: fs => A.normal f (A.word p fs)

theorem Core.word_mem (h : A.Core W J) (hp : p ∈ W) (fs : List R) :
    A.word p fs ∈ W := by
  induction fs with
  | nil => exact hp
  | cons f fs ih => exact h.normal f ih

theorem Core.power_mem (h : A.Core W J) (hp : p ∈ W) (n : ℕ) :
    (A.normal 1 ^ n) p ∈ W := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact h.normal 1 ih

/-- All nonempty normal words disappear at nonexceptional weights. -/
theorem Core.word_null (h : A.Core W J) (hn : ∀ f, Descends W J (A.normal f))
    (hp : p ∈ W) (hs : ∀ i x, J (A.spatial i x p) = 0)
    (hh : w ≠ 1/2) (ho : w ≠ 1) (f : R) (fs : List R) :
    J (A.word p (f :: fs)) = 0 := by
  induction fs generalizing f with
  | nil => exact LinearMap.congr_fun ((h.quotient hn hp hs).zero hh ho) f
  | cons g gs ih => exact hn f (h.word_mem hp (g :: gs)) (ih g)

variable {B : System 1 V}

theorem Core.word_invariant (h : B.Core W J) (hn : ∀ f, Descends W J (B.normal f))
    (hp : p ∈ W) (hs : ∀ i x, J (B.spatial i x p) = 0)
    (fs : List R) (i : Fin 3) (x : R) : J (B.spatial i x (B.word p fs)) = 0 := by
  induction fs generalizing i x with
  | nil => exact hs i x
  | cons f fs ih =>
    have hm := h.word_mem hp fs
    have hr := B.response J (B.word p fs) (fun j y g => hn g (h.spatial j y hm) (ih j y))
    rw [word,hr]
    have e := (h.quotient hn hm ih).one (ρ 1 i x f)
    rw [rho_full,stokes,zero_smul] at e
    rw [rho_full,← transition_apply,e,smul_zero]

/-- Reciprocal-density words retain only their individual mean smearings. -/
theorem Core.word_mean (h : B.Core W J) (hn : ∀ f, Descends W J (B.normal f))
    (hp : p ∈ W) (hs : ∀ i x, J (B.spatial i x p) = 0) (fs : List R) :
    J (B.word p fs) = (((fs.map avg).prod : ℝ) : ℂ) • J ((B.normal 1 ^ fs.length) p) := by
  induction fs with
  | nil => simp [word]
  | cons f fs ih =>
    have hm := h.word_mem hp fs
    have hi := h.word_invariant hn hp hs fs
    have hf : J (B.normal f (B.word p fs)) = (avg f : ℂ) • J (B.normal 1 (B.word p fs)) :=
      (h.quotient hn hm hi).one f
    have he := Descends.congr (hn 1) hm
      (W.smul_mem (((fs.map avg).prod : ℝ) : ℂ) (h.power_mem hp fs.length))
      (by rw [map_smul]; exact ih)
    rw [word,hf,he,map_smul,map_smul,smul_smul,List.map_cons,List.prod_cons,
      Complex.ofReal_mul,List.length_cons,pow_succ',Module.End.mul_apply]

#print axioms orthogonal
#print axioms Core.word_null
#print axioms Core.word_invariant
#print axioms Core.word_mean
end ADM.Quantum.DensityCov.System
