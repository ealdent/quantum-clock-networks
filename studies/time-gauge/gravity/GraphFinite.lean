import GraphCriterion
import ADMLinearLapse
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The joint graph over every finite lapse space

The torus integral is a nondegenerate pairing on every finite span of
lapses. Constant local fields independent of the canonical configuration
therefore suffice to prescribe an arbitrary real-linear operator on that
span. They are available even for a lapse supported on a proper subset.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 960000

def gram (Z : Submodule ℝ R) : Z →ₗ[ℝ] Module.Dual ℝ Z where
  toFun a :=
    { toFun := fun b => avg ((b:R)*a)
      map_add' := by intros; simp only [Submodule.coe_add,add_mul,map_add]
      map_smul' := by intros; simp only [Submodule.coe_smul,
        smul_mul_assoc,map_smul,RingHom.id_apply] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    change avg ((c:R)*(a+b:R)) = avg ((c:R)*a) + avg ((c:R)*b)
    rw [mul_add,map_add]
  map_smul' := by
    intro t a
    apply LinearMap.ext
    intro b
    change avg ((b:R)*(t • (a:R))) = t • avg ((b:R)*a)
    rw [mul_smul_comm,map_smul]

theorem gram_onto (Z : Submodule ℝ R) [FiniteDimensional ℝ Z] :
    Function.Surjective (gram Z) := by
  letI : FiniteDimensional ℝ (Module.Dual ℝ Z) :=
    Subspace.instModuleDualFiniteDimensional (K := ℝ) (V := ↥Z)
  have he : Module.finrank ℝ Z = Module.finrank ℝ (Module.Dual ℝ Z) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := ↥Z)).symm
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := ↥Z)
    (V₂ := Module.Dual ℝ ↥Z) he (f := gram Z)).mp ?_
  intro a b hab
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply avg_square
  rw [mul_sub,map_sub,sub_eq_zero]
  exact LinearMap.congr_fun hab (a-b)

theorem constant_output (a : R) (p : Wave) : LocalOutput (fun N => avg (N*a) • p) := by
  have h (N : R) : mult (weighted (region.constant a) N) p = avg (N*a) • p := by
    apply Subtype.ext
    funext z
    rw [mult_apply,weighted_value,Region.read_const,Submodule.coe_smul_of_tower,Pi.smul_apply,
      Complex.real_smul]
  simpa only [h] using LocalOutput.term (region.constant a) p

theorem sum_output {ι : Type} (s : Finset ι) (Y : ι → R → Wave)
    (h : ∀ i, LocalOutput (Y i)) : LocalOutput (fun N => ∑ i ∈ s, Y i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem interpolate (Z : Submodule ℝ R) [FiniteDimensional ℝ Z] (Y : Z →ₗ[ℝ] Wave) :
    ∃ F : R → Wave, LocalOutput F ∧ ∀ N : Z, F N = Y N := by
  letI : Module.Free ℝ Z := Module.Free.of_divisionRing ℝ ↥Z
  let b := Module.finBasis ℝ Z
  choose a ha using fun i => gram_onto Z (b.coord i)
  refine ⟨_,sum_output Finset.univ (fun i N => avg (N*(a i:R)) • Y (b i))
    (fun _ => constant_output _ _),fun N => ?_⟩
  have e (i) : avg ((N:R)*(a i:R)) = b.repr N i := LinearMap.congr_fun (ha i) N
  simp only [e,← map_smul,← map_sum, b.sum_repr]

theorem finite_graph (u : Interaction) (Λ : ℝ) (p : Wave)
    (Z : Submodule ℝ R) [FiniteDimensional ℝ Z] (Y : Z →ₗ[ℝ] Wave) :
    ∃ F : ℕ → Wave, Family F p ∧ (∀ N : Z, Family (fun k => H u Λ N (F k)) (Y N)) ∧
      (∀ w : J → L, Family (fun k => Calculus.D (region.shift w) (F k))
        (Calculus.D (region.shift w) p)) := by
  obtain ⟨A,hA,hY⟩ := interpolate Z Y
  obtain ⟨F,hF,h,hD⟩ := arbitrary_graph u Λ p hA
  exact ⟨F,hF,fun N => by rw [← hY N]; exact h _,hD⟩

theorem full_graph (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0) (p q : Wave) :
    ∃ F : ℕ → Wave, Family F p ∧ Family (fun k => H u Λ N (F k)) q := by
  have h : avg (N*N) ≠ 0 := fun he => hN (avg_square N he)
  obtain ⟨F,hF,e,_⟩ := arbitrary_graph u Λ p (constant_output N ((avg (N*N))⁻¹ • q))
  exact ⟨F,hF,by simpa only [smul_inv_smul₀ h] using e N⟩

#print axioms gram_onto
#print axioms constant_output
#print axioms sum_output
#print axioms interpolate
#print axioms finite_graph
#print axioms full_graph
end ADM.Quantum.HJ.Oscillation
