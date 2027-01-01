import GowdyTomographyLimit

/-! # Finite adaptive protocols also fail at two diagonal limits

At an internal node either test a fresh preparation or flip a fixed coin.
A leaf can randomize the reported pair of log areas arbitrarily.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints.Tomography
open Weyl (Time)
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 210000

abbrev Action := Setting ⊕ ↥(Icc (0:ℝ) 1)

def weight : Action → Point → ℝ
  | .inl a,z => chance z a
  | .inr p,_ => p.val

private theorem weight_bounds (a : Action) (z : Point) : 0 ≤ weight a z ∧ weight a z ≤ 1 := by
  cases a with
  | inl u => exact chance_bounds z u
  | inr p => exact p.property

private theorem weight_continuous (a : Action) : Continuous (weight a) := by
  cases a with
  | inl u => exact chance_continuous u
  | inr v =>
    change Continuous (fun _ : Point => v.val)
    exact continuous_const

private theorem weight_diagonal (a : Action) (s r : Time) : weight a (s,s) = weight a (r,r) := by
  cases a with
  | inl u => exact chance_diagonal s r u
  | inr _ => rw [weight,weight]

inductive Tree where
  | stop (μ : Measure (ℝ × ℝ)) (h : IsProbabilityMeasure μ)
  | split (a : Action) (yes no : Tree)

def Tree.law : Tree → Point → Measure (ℝ × ℝ)
  | .stop μ _,_ => μ
  | .split a l r,z =>
    ENNReal.ofReal (weight a z) • l.law z + ENNReal.ofReal (1-weight a z) • r.law z

instance Tree.probability (T : Tree) (z : Point) : IsProbabilityMeasure (T.law z) := by
  induction T with
  | stop _ h => exact h
  | split a l r hl hr =>
    obtain ⟨h₁,h₂⟩ := weight_bounds a z
    constructor
    simp [law,← ENNReal.ofReal_add h₁ (sub_nonneg.mpr h₂)]

theorem Tree.continuous (T : Tree) (A : Set (ℝ × ℝ)) :
    Continuous (fun z => (T.law z).real A) := by
  induction T with
  | stop μ _ =>
    simp only [law]
    exact continuous_const
  | split a l r hl hr =>
    have he (z : Point) : ((Tree.split a l r).law z).real A =
        weight a z * (l.law z).real A + (1-weight a z)*(r.law z).real A := by
      obtain ⟨h₁,h₂⟩ := weight_bounds a z
      rw [law,measureReal_def,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
        smul_eq_mul,smul_eq_mul,ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (l.law z) A))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (r.law z) A)),
        ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₁,
        ENNReal.toReal_ofReal (sub_nonneg.mpr h₂)]
      rfl
    simp_rw [he]
    have hc := weight_continuous a
    have hu : Continuous (fun _ : Point => (1:ℝ)) := continuous_const
    exact (hc.mul hl).add ((hu.sub hc).mul hr)

theorem Tree.diagonal (T : Tree) (s r : Time) : T.law (s,s) = T.law (r,r) := by
  induction T with
  | stop _ _ => rw [law,law]
  | split a l g hl hg => rw [law,law,weight_diagonal a s r,hl,hg]

theorem Tree.no_uniform (T : Tree) {K : Set Point} {δ ρ : ℝ} {s r : Time}
    (hs : (s,s) ∈ closure K) (hr : (r,r) ∈ closure K)
    (hd : 2*δ < |log s-log r|) (hρ : ρ < 1/2) :
    ∃ z ∈ K, ρ < (T.law z).real (failure id z δ) := by
  by_contra! h
  exact hρ.not_ge (collision_bound (fun A _ => T.continuous A)
    measurable_id hs hr (T.diagonal s r) ((diagonal_dist s r).symm ▸ hd) h)

#print axioms Tree.probability
#print axioms Tree.continuous
#print axioms Tree.diagonal
#print axioms Tree.no_uniform
end ADM.Gowdy.Endpoints.Tomography
