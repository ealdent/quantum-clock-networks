import DiffJetShearAxis

/-! # Sharpness of the fourth-jet dependence, including arbitrarily small displacements -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

namespace Sharp

def residual (a b : ℝ) : ℝ :=
  (coordinate (compose (second b) (first a)) 0 - coordinate (first a) 0) 2

theorem residual_eq (a b : ℝ) : residual a b = b * ((8:ℕ).factorial * a) := by
  rw [residual,Pi.sub_apply,composed_coordinate,first_coordinate,sub_zero]

theorem table_eq (a : ℝ) : jets 3 (lift (first a)) 0 = jets 3 id (0:Point) := by
  funext i
  exact first_jet a _ (Nat.le_of_lt_succ i.isLt)

theorem shift_eq (a b : ℝ) :
    axes (shiftTable 4 8 (0,jets 4 (lift (first a)) 0,jets 8 (lift (second b)) 0)) 2 =
      b * ((8:ℕ).factorial * a) := by
  have h := congrFun (change (first_inverse a).regular (second_inverse b).regular 0) 2
  rw [first_zero,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,mean_second_first,mean_first,sub_zero,zero_add] at h
  exact h.symm.trans (residual_eq _ _)

/-- Even with the entire outer shear fixed, no function of the third jet recovers
the change on any interval around the identity in the first family. -/
theorem no_third_jet {b : ℝ} (hb : b ≠ 0) (R : Table 3 Point Point → ℝ) :
    ¬ ∀ᶠ a : ℝ in 𝓝 0, residual a b = R (jets 3 (lift (first a)) 0) := by
  intro h
  simp only [residual_eq,table_eq] at h
  have z := h.self_of_nhds
  rw [mul_zero,mul_zero] at z
  have h' := h.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  obtain ⟨a,ha,hne⟩ := (h'.and self_mem_nhdsWithin).exists
  have e : a ≠ 0 := hne
  rw [← z] at ha
  exact mul_ne_zero hb (mul_ne_zero (by positivity) e) ha

/-- Over the whole shear family the error of any third-jet estimate fills the real line. -/
theorem all_errors {b : ℝ} (hb : b ≠ 0) (R : Table 3 Point Point → ℝ) :
    Function.Surjective (fun a => residual a b - R (jets 3 (lift (first a)) 0)) := by
  intro y
  let r := R (jets 3 id (0:Point))
  let m := ((8:ℕ).factorial : ℝ)
  have hm : m ≠ 0 := by unfold m; positivity
  refine ⟨((y + r) / b) / m,?_⟩
  simp only [residual_eq,table_eq]
  change b * (m * (((y+r)/b)/m)) - r = y
  rw [mul_div_cancel₀ _ hm,mul_div_cancel₀ _ hb,add_sub_cancel_right]

#print axioms residual_eq
#print axioms table_eq
#print axioms shift_eq
#print axioms no_third_jet
#print axioms all_errors
end Sharp
end Three
end ADM.DiffJet
