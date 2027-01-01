import TorusCanonicalCascadeStability

/-! # Simulation of independent trials on a single approximately common eigenstate -/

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

theorem born_prefix (A : ι → End) (y : ↥neutral) (i : ι) (r : Record ι n) :
    ev y (effect A (prefixEquiv ι n (i,r))) = ev (A i y) (effect A r) := by
  rw [born,born,W_prefix,ContinuousLinearMap.mul_apply]

theorem born_scale (A : ι → End) (y : ↥neutral) (v : ℂ) (r : Record ι n) :
    ev (v • y) (effect A r) = ‖v‖^2 * ev y (effect A r) := by
  rw [born,born,map_smul,norm_smul,mul_pow]

private theorem one_step (A : ι → End) (y : ↥neutral) (z : ι → ℂ) (i : ι) (r : Record ι n) :
    |ev y (effect A (prefixEquiv ι n (i,r))) -
      Trials.weight (fun k => ‖z k‖^2) (prefixEquiv ι n (i,r))| ≤
    |ev (A i y) (effect A r) - ev (z i • y) (effect A r)| +
      ‖z i‖^2 * |ev y (effect A r) - Trials.weight (fun k => ‖z k‖^2) r| := by
  rw [born_prefix,weight_prefix,born_scale]
  refine (abs_sub_le _ (‖z i‖^2 * ev y (effect A r)) _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg ‖z i‖)]

variable [Fintype ι]

/-- Twice total variation is at most twice the record length times the
joint Hilbert norm of the one-step errors. This includes the empty record. -/
theorem variation_energy (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) :
    ∑ r : Record ι n, |ev y (effect A r) - Trials.weight (fun i => ‖z i‖^2) r| ≤
      2 * (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖ ^ 2) := by
  induction n with
  | zero =>
    simp only [effect_empty,Pair.Sample.ev_one,hy,one_pow,Trials.weight,
      Finset.univ_eq_empty,Finset.prod_empty,sub_self,abs_zero,Finset.sum_const_zero,
      Nat.cast_zero,mul_zero,zero_mul,le_refl]
  | succ n ih =>
    have hx : ∑ i, ‖A i y‖ ^ 2 = 1 := by rw [norm_balance hA,hy,one_pow]
    have hu : ∑ i, ‖z i • y‖ ^ 2 = 1 := by simp_rw [norm_smul,hy,mul_one]; exact hz
    have h := suffix_distance hA n (fun i => A i y) (fun i => z i • y) hx hu
    rw [sum_prefix]
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun r _ => one_step A y z i r))).trans ?_
    simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
    rw [← Finset.sum_mul,hz,one_mul]
    refine (add_le_add h ih).trans_eq ?_
    push_cast
    ring

/-- An explicit bound for a common one-step error tolerance. -/
theorem variation (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ)
    (n : ℕ) :
    ∑ r : Record ι n, |ev y (effect A r) - Trials.weight (fun i => ‖z i‖^2) r| ≤
      2 * (n:ℝ) * (Fintype.card ι:ℝ) * δ := by
  refine (variation_energy hA hy hz n).trans ?_
  rw [mul_assoc (2 * (n:ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hk : (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card ι))
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he i) 2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)


/-- Coarse grain the whole record by an arbitrary predicate on its ordered outcomes. -/
def event (A : ι → End) (bad : Record ι n → Prop) : End :=
  ∑ r ∈ Finset.univ.filter bad, effect A r

theorem event_supported {B : Finset Site} (ha : ∀ i, Supported B (A i))
    (hs : ∀ i, Supported B (star (A i))) (bad : Record ι n → Prop) :
    Supported B (event A bad) := by
  suffices ∀ r : Finset (Record ι n), Supported B (∑ x ∈ r, effect A x) from this _
  intro r
  induction r using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_supported _
  | @insert x r hx ih =>
    rw [Finset.sum_insert hx]
    exact (effect_supported ha hs x).add ih

private theorem half_distance (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    {p : ι → ℝ} (hp : ∑ i, p i = 1) (bad : Record ι n → Prop) :
    2 * |ev y (event A bad) - Trials.risk p bad| ≤
      ∑ r : Record ι n, |ev y (effect A r) - Trials.weight p r| := by
  let S := Finset.univ.filter bad
  let f (r : Record ι n) := ev y (effect A r) - Trials.weight p r
  have h : ∑ r, f r = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib,← map_sum,total hA,Pair.Sample.ev_one,hy,one_pow,
      Trials.weight_sum hp,sub_self]
  have hneg : ∑ r ∈ Sᶜ, f r = -(∑ r ∈ S, f r) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm,S.sum_add_sum_compl,h])
  unfold event Trials.risk Trials.mass
  rw [map_sum,← Finset.sum_sub_distrib,two_mul]
  change |∑ r ∈ S, f r| + |∑ r ∈ S, f r| ≤ ∑ r, |f r|
  have hcomp := Finset.abs_sum_le_sum_abs f Sᶜ
  rw [hneg,abs_neg] at hcomp
  exact (add_le_add (Finset.abs_sum_le_sum_abs f S) hcomp).trans_eq
    (S.sum_add_sum_compl (fun r => |f r|))

theorem event_energy (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (bad : Record ι n → Prop) :
    |ev y (event A bad) - Trials.risk (fun i => ‖z i‖^2) bad| ≤
      (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖ ^ 2) := by
  have h := (half_distance hA hy hz bad).trans (variation_energy hA hy hz n)
  rw [mul_assoc] at h
  exact le_of_mul_le_mul_left h (by norm_num)

theorem event_bound (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ)
    (bad : Record ι n → Prop) :
    |ev y (event A bad) - Trials.risk (fun i => ‖z i‖^2) bad| ≤
      (n:ℝ) * (Fintype.card ι:ℝ) * δ := by
  have h := (half_distance hA hy hz bad).trans (variation hA hy hz hd he n)
  rw [mul_assoc 2, mul_assoc 2] at h
  exact le_of_mul_le_mul_left h (by norm_num)

#print axioms event_supported
#print axioms event_energy
#print axioms event_bound

#print axioms born_prefix
#print axioms variation_energy
#print axioms variation

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
