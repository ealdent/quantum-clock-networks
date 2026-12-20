import Formal.ClockCircuitReadDeterminant

/-!
Put arbitrary range vectors on the circuit labels as
columns. The determinant always vanishes. Twisting one
column by a multiplier separating two local energies
allows a nonzero determinant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircuitRead
open Readout Resonance Register Offset Apparatus Grouped

open Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def table (ρ : Mat Z) (S : Finset Z) (u : S → Z → ℂ) : Matrix S S ℂ :=
  Matrix.of fun i j => op ρ (u j) i.val

def perturb (ρ : Mat Z) (F : Z → ℝ) (g : ℝ → ℂ) (k : S)
    (u : S → Z → ℂ) : Matrix S S ℂ :=
  Matrix.of fun i j => (if j = k then g (F i.val) else 1) * op ρ (u j) i.val

theorem singular (h : Circuit ρ S) (u : S → Z → ℂ) : (table ρ S u).det = 0 := by
  by_contra m
  have g := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (table ρ S u)).mpr (isUnit_iff_ne_zero.mpr m))
  apply h.dependent
  intro y
  obtain ⟨c,a⟩ := g (fun i => y i.val)
  refine ⟨∑ j : S, c j • u j,fun i p => ?_⟩
  have z : ∑ j : S, op ρ (u j) i * c j = y i := congrFun a ⟨i,p⟩
  rw [map_sum,Finset.sum_apply,← z]
  exact sum_congr rfl fun _ _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem nonsingular (h : Minimal F ρ S) (k l : S) {g : ℝ → ℂ}
    (c : g (F k.val) ≠ g (F l.val)) (a : g (F k.val) ≠ 0) :
    ∃ u, (perturb ρ F g k u).det ≠ 0 := by
  obtain ⟨w,r,m⟩ := twist h k.property l.property c a
  let b := fun i => g (F i) * op ρ w i
  choose t e using fun j : S => m.rest j.val j.property
  let u := fun j : S => if j = k then w else t j
  refine ⟨u,broken _ (fun i => b i.val) k ?_ ?_ r ?_⟩
  · intro i j n
    change (if j = k then g (F i.val) else 1) * op ρ (u j) i.val = b i.val
    by_cases z : j=k
    · rw [if_pos z,show u j = w from if_pos z]
    rw [if_neg z,one_mul,show u j = t j from if_neg z]
    exact e j i.val (mem_erase.mpr ⟨fun d => n (Subtype.ext d.symm),i.property⟩)
  · simp only [perturb,Matrix.of_apply,if_true,u,b]
  intro i n
  simp only [perturb,Matrix.of_apply,if_neg n,one_mul,u]
  exact mismatch m (e i)

end ClockNetwork.CircuitRead
