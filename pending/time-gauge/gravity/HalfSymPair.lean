import HalfSymContact

/-!
# Degeneracy of pairings and a finite symmetry test

Only linearity in the second argument is used. No regularity or
additivity at all is imposed on the first argument of the pairing.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000

namespace Pair
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def comm (A B : Module.End ℂ E) := A*B - B*A

theorem comm_apply (A B : Module.End ℂ E) (x : E) :
    comm A B x = A (B x) - B (A x) := rfl

def Central (A V : Module.End ℂ E) (k : ℝ) : Prop :=
  ∀ x, comm (comm A V) (comm (comm A V) V) x = (k:ℂ) • x

def Sym (B : E → E →ₗ[ℂ] ℂ) (A : Module.End ℂ E) : Prop :=
  ∀ x y, B x (A y) = B (A x) y

def defect (B : E → E →ₗ[ℂ] ℂ) (A : Module.End ℂ E) (x y : E) :=
  B x (A y) - B (A x) y

variable {A V : Module.End ℂ E} {B : E → E →ₗ[ℂ] ℂ} {k : ℝ} {x y : E}

/-- Exact cost of symmetry on just four pairs. The two vectors can differ. -/
theorem balance (B : E → E →ₗ[ℂ] ℂ) (e : Central A V k)
    (hx : comm A V x = 0) (hy : comm A V y = 0) :
    let z := comm (comm A V) V y
    (k:ℂ) * B x y =
      (defect B A x (V z) - defect B V x (A z)) +
      (defect B V (A x) z - defect B A (V x) z) := by
  let z := comm (comm A V) V y
  have h : A (V z) - V (A z) = (k:ℂ) • y := by
    have q := e y
    rw [comm_apply,hy,map_zero,sub_zero] at q
    exact q
  have a : A (V x) = V (A x) := sub_eq_zero.mp hx
  have b := congrArg (B x) h
  rw [map_sub,map_smul,smul_eq_mul] at b
  rw [← b]
  change _ = (defect B A x (V z) - defect B V x (A z)) +
      (defect B V (A x) z - defect B A (V x) z)
  unfold defect
  rw [a]
  abel

theorem invariant_null (e : Central A V k) (hk : k ≠ 0)
    (hA : Sym B A) (hV : Sym B V) (hx : comm A V x = 0) (hy : comm A V y = 0) :
    B x y = 0 := by
  have h := balance B e hx hy
  have dA (p q : E) : defect B A p q = 0 := sub_eq_zero.mpr (hA p q)
  have dV (p q : E) : defect B V p q = 0 := sub_eq_zero.mpr (hV p q)
  simp only [dA,dV,sub_self,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hk)

/-- The four residuals need no symmetry hypothesis anywhere else. -/
theorem four_test (e : Central A V k) (hx : comm A V x = 0) (hn : B x x = 1)
    (ε : ℝ) (d₁ : ‖defect B A x (V (comm (comm A V) V x))‖ ≤ ε)
    (d₂ : ‖defect B V x (A (comm (comm A V) V x))‖ ≤ ε)
    (d₃ : ‖defect B V (A x) (comm (comm A V) V x)‖ ≤ ε)
    (d₄ : ‖defect B A (V x) (comm (comm A V) V x)‖ ≤ ε) :
    |k|/4 ≤ ε := by
  have h := balance B e hx hx
  rw [hn,mul_one] at h
  have hnorm : |k| ≤ (ε + ε) + (ε + ε) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,h]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add d₁ d₂))
      ((norm_sub_le _ _).trans (add_le_add d₃ d₄)))
  linarith

end Pair

variable {W : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ} {N : R}

theorem central_full (u : Interaction) (Λ : ℝ) (N : R) :
    Pair.Central (halfH u Λ N) (mult metric.v) (coef N) := by
  intro x
  exact DFunLike.congr_fun (nested u Λ N) x

theorem central_on (hH : ∀ p ∈ W, halfH u Λ N p ∈ W)
    (hV : ∀ p ∈ W, mult metric.v p ∈ W) :
    Pair.Central (E := ↥W) ((halfH u Λ N).restrict (p := W) hH) ((mult metric.v).restrict (p := W) hV) (coef N) := by
  intro x
  apply Subtype.ext
  exact central_full u Λ N x.val

def SymmetricOn (B : W → W →ₗ[ℂ] ℂ) (A : Module.End ℂ Wave) : Prop :=
  ∃ h : ∀ p ∈ W, A p ∈ W, Pair.Sym (E := ↥W) B (A.restrict (p := W) h)

/-- The restriction of the pairing to the invariant-vector subspace vanishes. -/
theorem C_null {B : W → W →ₗ[ℂ] ℂ} (hN : N ≠ 0)
    (hH : SymmetricOn B (halfH u Λ N)) (hV : SymmetricOn B (mult metric.v))
    {x y : W} (hx : C u Λ N x.val = 0) (hy : C u Λ N y.val = 0) :
    B x y = 0 := by
  obtain ⟨a,hA⟩ := hH
  obtain ⟨v,hv⟩ := hV
  exact Pair.invariant_null (E := ↥W) (B := B) (x := x) (y := y) (central_on a v) (coef_pos hN).ne' hA hv
    (Subtype.ext hx) (Subtype.ext hy)

theorem seed_null {B : W → W →ₗ[ℂ] ℂ} (hN : N ≠ 0) (hs : seed ∈ W)
    (hH : SymmetricOn B (halfH u Λ N)) (hV : SymmetricOn B (mult metric.v)) :
    B ⟨seed,hs⟩ ⟨seed,hs⟩ = 0 :=
  C_null hN hH hV (C_seed u Λ N) (C_seed u Λ N)

#print axioms Pair.balance
#print axioms Pair.invariant_null
#print axioms Pair.four_test
#print axioms central_full
#print axioms central_on
#print axioms C_null
#print axioms seed_null
end ADM.Quantum.Half
