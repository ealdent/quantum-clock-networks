import TorusCanonicalCascade
import TorusGravitonSequenceDisturbance
/-! # Coherent error of the ordered record for a single preparation -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
open scoped Classical InnerProductSpace BigOperators
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM Positive)
open Trials (Record)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {ι : Type*} {n : ℕ} {A : ι → End} {y : ↥neutral} {z : ι → ℂ} {δ : ℝ}

/-- The phases of the ideal outcomes are retained in the path comparison. -/
def amplitude (z : ι → ℂ) (r : Record ι n) : ℂ := ∏ j, z (r j)

theorem amplitude_sq (z : ι → ℂ) (r : Record ι n) :
    ‖amplitude z r‖^2 = Trials.weight (fun i => ‖z i‖^2) r := by
  rw [amplitude,norm_prod,Trials.weight,Finset.prod_pow]

theorem amplitude_prefix (z : ι → ℂ) (i : ι) (x : Record ι n) :
    amplitude z (prefixEquiv ι n (i,x)) = z i * amplitude z x := by
  change amplitude z (Fin.cons (α:=fun _ => ι) i x) = _
  unfold amplitude
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

/-- Relabel a finite collection, so the sequence estimate on small types
also applies to alphabets in arbitrary universes. -/
private theorem finite_triangle {κ : Type*} [Fintype κ] (f g : κ → ↥neutral)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∑ i, ‖f i‖^2 ≤ a^2)
    (hg : ∑ i, ‖g i‖^2 ≤ b^2) :
    ∑ i, ‖f i + g i‖^2 ≤ (a+b)^2 := by
  let e := (Fintype.equivFin κ).symm
  refine (e.sum_comp (fun i => ‖f i+g i‖^2)).symm.le.trans ?_
  exact Pair.Sequence.minkowski (f:=fun i => f (e i)) (g:=fun i => g (e i))
    ha hb ((e.sum_comp _).le.trans hf) ((e.sum_comp _).le.trans hg)

variable [Fintype ι]

theorem path_bound (hA : ∑ i, star (A i) * A i = 1) (hz : ∑ i, ‖z i‖^2 = 1)
    (hd : 0 ≤ δ) (he : ∑ i, ‖A i y - z i • y‖^2 ≤ δ^2) (n : ℕ) :
    ∑ r : Record ι n, ‖W A r y - amplitude z r • y‖^2 ≤ ((n:ℝ) * δ)^2 := by
  induction n with
  | zero =>
    simp only [W_empty,ContinuousLinearMap.one_apply,amplitude,Finset.univ_eq_empty,
      Finset.prod_empty,one_smul,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    let f (r : ι × Record ι n) := W A r.2 (A r.1 y - z r.1 • y)
    let g (r : ι × Record ι n) := z r.1 • (W A r.2 y - amplitude z r.2 • y)
    have hf : ∑ r, ‖f r‖^2 ≤ δ^2 := by
      rw [Fintype.sum_prod_type]
      simp only [f,isometry hA]
      exact he
    have hg : ∑ r, ‖g r‖^2 ≤ ((n:ℝ) * δ)^2 := by
      rw [Fintype.sum_prod_type]
      simp only [g,norm_smul,mul_pow,← Finset.mul_sum]
      rw [← Finset.sum_mul,hz,one_mul]
      rwa [mul_pow] at ih
    rw [← (prefixEquiv ι n).sum_comp (fun r => ‖W A r y - amplitude z r • y‖^2),
      Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * δ)]
    refine le_trans ?_ (finite_triangle f g hd (by positivity) hf hg)
    apply le_of_eq
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,r⟩ _
    simp only [W_prefix,amplitude_prefix,ContinuousLinearMap.mul_apply,f,g,map_sub,
      map_smul,smul_sub,smul_smul,sub_add_sub_cancel]

/-- No normalization of the input vector is needed. -/
theorem path_energy (hA : ∑ i, star (A i) * A i = 1) (hz : ∑ i, ‖z i‖^2 = 1)
    (y : ↥neutral) (n : ℕ) :
    ∑ r : Record ι n, ‖W A r y - amplitude z r • y‖^2 ≤
      (n:ℝ)^2 * ∑ i, ‖A i y - z i • y‖^2 := by
  have hp : 0 ≤ ∑ i, ‖A i y - z i • y‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := path_bound hA hz (Real.sqrt_nonneg _) (Real.sq_sqrt hp).symm.le n
  rwa [mul_pow,Real.sq_sqrt hp] at hh

#print axioms amplitude_sq
#print axioms path_bound
#print axioms path_energy

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
