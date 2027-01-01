import BargmannRaise
import BargmannMatrix

/-! # Occupation matrix stability under finite-cutoff inclusions -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable {κ : Type}

def raiseLabel (e : ι ↪ κ) (l : Label ι) : Label κ := (e l.1,l.2)

theorem raiseLabel_flip (e : ι ↪ κ) (l : Label ι) :
    raiseLabel e (flip l) = flip (raiseLabel e l) := rfl

theorem labels_raise (e : ι ↪ κ) (μ ν : Multiset ι) :
    (labels (μ.map e) (ν.map e)).Perm ((labels μ ν).map (raiseLabel e)) := by
  have hp (w : Multiset ι) : (w.map e).toList.Perm (w.toList.map e) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,← Multiset.map_coe,Multiset.coe_toList]
  rw [labels,labels,List.map_append,List.map_map,List.map_map]
  have h₁ := (hp μ).map (fun i => (i,true))
  have h₂ := (hp ν).map (fun i => (i,false))
  rw [List.map_map] at h₁ h₂
  exact h₁.append h₂

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {x : Phase ι} {s : ℝ} {f : Phase κ → ℂ}

theorem weight_raise (e : ι ↪ κ) (μ : Multiset ι) : weight (μ.map e) = weight μ := by
  let B := Finset.univ.image e
  have he : ∏ j ∈ B, (((μ.map e).count j).factorial : ℝ) =
      ∏ j : κ, (((μ.map e).count j).factorial : ℝ) := by
    refine Finset.prod_subset (Finset.subset_univ _) ?_
    intro j _ hj
    have hz : j ∉ μ.map e := by
      intro hh
      obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hh
      exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    simp only [Multiset.count_eq_zero_of_notMem hz,Nat.factorial_zero,Nat.cast_one]
  unfold weight
  rw [← he]
  unfold B
  rw [Finset.prod_image e.injective.injOn]
  simp only [Multiset.count_map_eq_count' _ _ e.injective]

theorem D_raise (e : ι ↪ κ) (l : Label ι) (hf : DifferentiableAt ℝ f (raise e x)) :
    D l (f ∘ raise e) x = D (raiseLabel e l) f (raise e x) := by
  rw [D,(hf.hasFDerivAt.comp x (raise e).hasFDerivAt).fderiv]
  simp only [D,ContinuousLinearMap.comp_apply,raise_axis,raiseLabel]

theorem jet_raise_fin (e : ι ↪ κ) (w : List (Label ι))
    (hf : ContDiffAt ℝ w.length f (raise e x)) :
    jet w (f ∘ raise e) x = jet (w.map (raiseLabel e)) f (raise e x) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    have he : jet w (f ∘ raise e) =ᶠ[𝓝 x] (jet (w.map (raiseLabel e)) f ∘ raise e) := by
      filter_upwards [(raise e).continuous.continuousAt.eventually
        (hf.eventually (by simp))] with y hy
      exact ih (hy.of_le (Nat.cast_le.mpr (by simp)))
    have hh : DifferentiableAt ℝ (jet (w.map (raiseLabel e)) f) (raise e x) :=
      jet_deriv _ (by rw [List.length_map]; exact hf)
    exact ((D_congr l he).eq_of_nhds).trans (D_raise e l hh)

theorem jet_raise (e : ι ↪ κ) (w : List (Label ι))
    (hf : ContDiffAt ℝ ∞ f (raise e x)) :
    jet w (f ∘ raise e) x = jet (w.map (raiseLabel e)) f (raise e x) :=
  jet_raise_fin e w (contDiffAt_infty.mp hf _)

theorem entry_raise_fin (e : ι ↪ κ) (μ ν : Multiset ι)
    (hf : ContDiffAt ℝ (labels μ ν).length f (origin s)) :
    entry f s (μ.map e) (ν.map e) = entry (f ∘ raise e) s μ ν := by
  unfold entry
  have he := labels_raise e μ ν
  have hh : ContDiffAt ℝ (labels (μ.map e) (ν.map e)).length f (origin s) := by
    rwa [he.length_eq,List.length_map]
  rw [weight_raise,weight_raise,jet_perm_fin he hh,
    jet_raise_fin e _ (by rwa [raise_origin]),raise_origin]

theorem entry_raise (e : ι ↪ κ) (μ ν : Multiset ι) (hf : ContDiffAt ℝ ∞ f (origin s)) :
    entry f s (μ.map e) (ν.map e) = entry (f ∘ raise e) s μ ν :=
  entry_raise_fin e μ ν (contDiffAt_infty.mp hf _)

theorem entry_raise_germ (e : ι ↪ κ) (μ ν : Multiset ι) {g : Phase ι → ℂ}
    (hf : ContDiffAt ℝ ∞ f (origin s)) (he : f ∘ raise e =ᶠ[𝓝 (origin s)] g) :
    entry f s (μ.map e) (ν.map e) = entry g s μ ν := by
  rw [entry_raise e μ ν hf]
  unfold entry
  rw [jet_congr_at _ he]

#print axioms labels_raise
#print axioms weight_raise
#print axioms jet_raise_fin
#print axioms entry_raise
#print axioms entry_raise_germ
end ADM.Quantum.Bargmann
