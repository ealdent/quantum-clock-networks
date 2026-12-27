import Formal.ClockFrameShellPair

/-!
Move one vector without touching earlier, already aligned vectors. A complex rank-one update works even when the overlap is not real.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}

def turn (x : X → ℂ) (a : ℂ) := 1 - a⁻¹ • ray x

theorem balance (h : dot v v = dot w w) :
    dot (v-w) (v-w) = dot (v-w) v + conj (dot (v-w) v) := by
  rw [dual,dot_sub_r,dot_sub_r,dot_sub_l,dot_sub_l,h]
  ring

theorem different (h : dot v v = dot w w) (n : v ≠ w) :
    dot (v-w) v ≠ 0 := by
  intro e
  have g := balance h
  rw [e,map_zero,add_zero,dot_self,Complex.ofReal_eq_zero] at g
  exact n (sub_eq_zero.mp ((weight_zero _).mp g))

theorem update (x v : X → ℂ) (a : ℂ) :
    (turn x a) *ᵥ v = v - (a⁻¹ * dot x v) • x := by
  rw [turn,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    ray,Matrix.vecMulVec_mulVec,← smul_smul]
  congr 2
  ext i
  exact mul_comm _ _

theorem unit (e : dot x x = a + conj a) (n : a ≠ 0) : BasisChange (turn x a) := by
  have p : (ray x).conjTranspose = ray x := by
    rw [ray,Matrix.conjTranspose_vecMulVec,star_star]
  have q : ray x * ray x = (a + conj a) • ray x := by
    rw [ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,← e]
    rfl
  have m : conj a ≠ 0 := by simpa using n
  have f : (conj a)⁻¹ * a⁻¹ * (a+conj a) = a⁻¹ + (conj a)⁻¹ := by
    field_simp
    ring
  rw [BasisChange,turn,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,p,Complex.star_def,map_inv₀,sub_mul,one_mul,mul_sub,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,q,smul_smul,smul_smul,f,add_smul]
  abel

theorem one_step (h : dot v v = dot w w) :
    ∃ U : Mat X, BasisChange U ∧ U *ᵥ v = w ∧
      ∀ x, dot v x = dot w x → U *ᵥ x = x := by
  by_cases n : v = w
  · exact ⟨1,UnitaryAverage.identity _,by rw [Matrix.one_mulVec,n],
      fun x _ => Matrix.one_mulVec x⟩
  have q := different h n
  refine ⟨_,unit (balance h) q,?_,?_⟩
  · rw [update,inv_mul_cancel₀ q,one_smul,sub_sub_cancel]
  intro x e
  rw [update,dot_sub_l x v w,e,sub_self,mul_zero,zero_smul,sub_zero]

end ClockNetwork.RayFrame
