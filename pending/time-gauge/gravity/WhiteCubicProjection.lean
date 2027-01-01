import WhiteCubicDerivative
import OscillatorApproxProjection

/-! # Actual Galerkin cutoffs on the scalar polynomial core
The projected functions converge pointwise on every smooth field.
Their Gaussian norms diverge even after arbitrary subtractions outside
the third Hermite sector. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open Oscillator.Approx
open Classical

private theorem mean_mem {F : R → R} (h : Cyl F) :
    (fun x => (avg (F x) : ℂ)) ∈ polys := by
  induction h with
  | const f => exact constant_mem _
  | add _ _ i j =>
    simp only [map_add,Complex.ofReal_add]
    exact polys.add_mem i j
  | step f _ i =>
    simp only [map_smul,smul_eq_mul,Complex.ofReal_mul]
    exact polys.mul_mem (B_mem f) i

/-- Galerkin cubic, a genuine polynomial in the Gaussian core. -/
def projected (A : Projection) (a : R) (c : ℂ) : P :=
  ⟨moment A.map a c 3,by
    have e : Cyl (fun x => a * A.map x ^ 3) := by
      simpa only [pow_succ,pow_zero,one_mul] using
        (Cyl.const a).mul ((A.finite.mul A.finite).mul A.finite)
    exact polys.mul_mem (constant_mem c) (mean_mem e)⟩

theorem projected_apply (A : Projection) (a : R) (c : ℂ) (x : R) :
    (projected A a c).val x = c * (avg (a*(A.map x)^3) : ℂ) := rfl

theorem projected_coefficient (A : Projection) (a : R) (c : ℂ) (f g h : R) :
    coefficient (embed (projected A a c)) f g h =
      localForm a (6*c) (A.map f) (A.map g) (A.map h) :=
  coefficient_of_third (third_moment A.map a f g h c)

/-- No restriction on the norm, or the cutoff dependence, of subtractions
orthogonal to the third sector. -/
def Invisible (ψ : Space) : Prop := ∀ f g h, coefficient ψ f g h = 0

theorem invisible_layer {p : P} {n : ℕ} (hp : Layer n p) (hn : n ≠ 3) :
    Invisible (embed p) := by
  intro f g h
  rw [coefficient,embed_inner]
  exact (wick_layer f g h).orthogonal hp (Ne.symm hn)

theorem invisible_linear (c : ℂ) (f : R) : Invisible (c • embed (field f)) := by
  intro a b d'
  rw [coefficient,inner_smul_right]
  change c * coefficient (embed (field f)) a b d' = 0
  rw [coefficient_core,d_field,d_lit,map_zero,map_zero,mul_zero]

theorem invisible_zero : Invisible 0 := fun _ _ _ => inner_zero_right _

theorem projected_floor {a : R} (ha : a ≠ 0) :
    ∃ K : ℕ, ∀ (n : ℕ) (c : ℂ) (A : Projection) (u : Space),
      A.map a = a → (∀ i < n, A.map (HJ.mode (K+i)) = HJ.mode (K+i)) →
      Invisible u →
      (n:ℝ) * ‖6*c‖^2 * variance a / 16 ≤ ‖embed (projected A a c) - u‖^2 := by
  obtain ⟨K,hK⟩ := cutoff_floor ha
  refine ⟨K,fun n c A u e h hu => hK n (6*c) _ ?_⟩
  intro i hi
  rw [coefficient,inner_sub_right]
  change coefficient (embed (projected A a c)) a _ _ - coefficient u a _ _ = _
  rw [projected_coefficient,hu,sub_zero,e,h i hi,localForm_target]

theorem eventually_fixes (x : R) :
    ∀ᶠ s : Finset R in atTop, (Projection.onto s).map x = x := by
  filter_upwards [eventually_ge_atTop ({x} : Finset R)] with s hs
  exact Projection.fixes (hs (Finset.mem_singleton_self _))

theorem projected_eventually (a : R) (c : ℂ) (x : R) :
    ∀ᶠ s : Finset R in atTop,
      (projected (Projection.onto s) a c).val x = c * (avg (a*x^3) : ℂ) := by
  filter_upwards [eventually_fixes x] with s hs
  rw [projected_apply,hs]

theorem projected_diverge {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (u : Finset R → Space) (hu : ∀ s, Invisible (u s)) :
    Tendsto (fun s => ‖embed (projected (Projection.onto s) a c) - u s‖^2) atTop atTop := by
  apply norm_blowup ha (mul_ne_zero (by norm_num : (6:ℂ) ≠ 0) hc)
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_fixes a,eventually_fixes (HJ.mode k)] with s hs hk
  rw [coefficient,inner_sub_right]
  change _ = coefficient (embed (projected (Projection.onto s) a c)) a _ _ -
    coefficient (u s) a _ _
  rw [projected_coefficient,hu s,sub_zero,hs,hk,localForm_target]

#print axioms projected_coefficient
#print axioms invisible_layer
#print axioms invisible_linear
#print axioms projected_floor
#print axioms projected_eventually
#print axioms projected_diverge
end ADM.Quantum.HalfFock.WhiteCubic
