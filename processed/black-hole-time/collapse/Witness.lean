import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Scalar reduction of an undated record-versus-interference test.
   p,q are subnormalized branch masses. u,v are the two weighted errors.
   No chronology of outcomes occurs in the statements. -/
noncomputable section
open Real
namespace ExteriorWitness

def feasible (p q d u v : ℝ) :=
  0 ≤ u ∧ u ≤ p ∧ 0 ≤ v ∧ v ≤ q ∧ u+v ≤ d

def signal (p q u v : ℝ) :=
  Real.sqrt ((p-u)*v) + Real.sqrt (u*(q-v))

theorem bound_at_cost (p q d u v : ℝ) (h : feasible p q d u v) :
    (signal p q u v)^2 +
     (Real.sqrt ((p-u)*u) - Real.sqrt ((q-v)*v))^2 =
    (u+v)*(p+q-(u+v)) := by
  obtain ⟨hu,hpu,hv,hqv,_⟩ := h
  have hp := sub_nonneg.mpr hpu
  have hq := sub_nonneg.mpr hqv
  have m : Real.sqrt ((p-u)*v) * Real.sqrt (u*(q-v)) =
      Real.sqrt ((p-u)*u) * Real.sqrt ((q-v)*v) := by
    rw [← Real.sqrt_mul (mul_nonneg hp hv), ← Real.sqrt_mul (mul_nonneg hp hu)]
    congr 1
    ring
  unfold signal
  rw [add_sq, sub_sq, Real.sq_sqrt (mul_nonneg hp hv), Real.sq_sqrt (mul_nonneg hu hq),
      Real.sq_sqrt (mul_nonneg hp hu), Real.sq_sqrt (mul_nonneg hq hv)]
  linarith only [m]

theorem ceiling (p q d u v : ℝ) (h : feasible p q d u v) :
    (signal p q u v)^2 ≤ p*q := by
  obtain ⟨hu,hpu,hv,hqv,_⟩ := h
  have hp := sub_nonneg.mpr hpu
  have hq := sub_nonneg.mpr hqv
  have m : Real.sqrt ((p-u)*v) * Real.sqrt (u*(q-v)) =
      Real.sqrt ((p-u)*(q-v)) * Real.sqrt (u*v) := by
    rw [← Real.sqrt_mul (mul_nonneg hp hv), ← Real.sqrt_mul (mul_nonneg hp hq)]
    congr 1
    ring
  have t := sq_nonneg (Real.sqrt ((p-u)*(q-v)) - Real.sqrt (u*v))
  rw [sub_sq, Real.sq_sqrt (mul_nonneg hp hq), Real.sq_sqrt (mul_nonneg hu hv)] at t
  unfold signal
  rw [add_sq,Real.sq_sqrt (mul_nonneg hp hv),Real.sq_sqrt (mul_nonneg hu hq)]
  linarith only [m,t]

theorem budget (p q d u v : ℝ) (h : feasible p q d u v)
    (hp : d ≤ p) (hq : d ≤ q) :
    (signal p q u v)^2 ≤ d*(p+q-d) := by
  have he := h.2.2.2.2
  have t : 0 ≤ p+q-d-(u+v) := by linarith
  have m := mul_nonneg (sub_nonneg.mpr he) t
  have c := bound_at_cost p q d u v h
  linarith only [c,m,sq_nonneg (Real.sqrt ((p-u)*u) - Real.sqrt ((q-v)*v))]

theorem zero_record_error (p q u v : ℝ) (h : feasible p q 0 u v) :
    signal p q u v = 0 := by
  obtain ⟨hu,_,hv,_,m⟩ := h
  have a : u=0 := by linarith
  have b : v=0 := by linarith
  simp [signal,a,b]

theorem attain_budget (p q d : ℝ) (hd : 0 ≤ d) (hp : d ≤ p) (hq : d ≤ q) :
    ∃ u v, feasible p q d u v ∧ (signal p q u v)^2 = d*(p+q-d) := by
  by_cases z : p+q-2*d=0
  · have a : p=d := by linarith
    have b : q=d := by linarith
    subst p
    subst q
    refine ⟨d,0,⟨hd,le_rfl,le_rfl,hd,by ring_nf; exact le_rfl⟩,?_⟩
    simp [signal,Real.sq_sqrt (mul_nonneg hd hd)]
  have g : 0 < p+q-2*d := lt_of_le_of_ne (by linarith) (Ne.symm z)
  let u := d*(q-d)/(p+q-2*d)
  let v := d*(p-d)/(p+q-2*d)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hd (sub_nonneg.mpr hq)) g.le
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hd (sub_nonneg.mpr hp)) g.le
  have add : u+v=d := by
    unfold u v
    rw [← add_div, div_eq_iff z]
    ring
  have match_terms : (p-u)*u=(q-v)*v := by
    have j : u * (p+q-2*d) = d*(q-d) := div_mul_cancel₀ _ z
    have k : v = d-u := by linarith
    rw [k]
    linarith only [j]
  have r : feasible p q d u v := ⟨hu,by linarith,hv,by linarith,add.le⟩
  refine ⟨u,v,r,?_⟩
  have h := bound_at_cost p q d u v r
  simpa only [match_terms,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,add] using h

theorem attain_ceiling (p q d : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : min p q ≤ d) :
    ∃ u v, feasible p q d u v ∧ (signal p q u v)^2=p*q := by
  rcases le_total p q with k|k
  · rw [min_eq_left k] at h
    refine ⟨p,0,⟨hp,le_rfl,le_rfl,hq,by simpa using h⟩,?_⟩
    simp [signal,Real.sq_sqrt (mul_nonneg hp hq)]
  · rw [min_eq_right k] at h
    refine ⟨0,q,⟨le_rfl,hp,hq,le_rfl,by simpa using h⟩,?_⟩
    simp [signal,Real.sq_sqrt (mul_nonneg hp hq)]

def peak (p q d : ℝ) :=
  if d ≤ min p q then d*(p+q-d) else p*q

theorem optimum (p q d : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    (∀ u v, feasible p q d u v → (signal p q u v)^2 ≤ peak p q d) ∧
    ∃ u v, feasible p q d u v ∧ (signal p q u v)^2 = peak p q d := by
  unfold peak
  split
  · rename_i h
    have k := le_min_iff.mp h
    exact ⟨fun u v e => budget p q d u v e k.1 k.2, attain_budget p q d hd k.1 k.2⟩
  · rename_i h
    exact ⟨fun u v e => ceiling p q d u v e, attain_ceiling p q d hp hq (le_of_not_ge h)⟩

/-- Positive block tests reduce to two scalar estimates. Their common
    optimum has a second upper bound given by unrestricted visibility. -/
theorem joint_bound (p q d u v g h c : ℝ)
    (hF : feasible p q d u v) (a : 0 ≤ g) (b : 0 ≤ h)
    (r : g^2 ≤ (p-u)*v) (s : h^2 ≤ u*(q-v)) (t : g+h ≤ c) :
    (g+h)^2 ≤ min (peak p q d) (c^2) := by
  have a' : g ≤ Real.sqrt ((p-u)*v) := by
    rw [← Real.sqrt_sq a]
    exact Real.sqrt_le_sqrt r
  have b' : h ≤ Real.sqrt (u*(q-v)) := by
    rw [← Real.sqrt_sq b]
    exact Real.sqrt_le_sqrt s
  have h' := hF
  obtain ⟨hu,hpu,hv,hqv,hd⟩ := h'
  have e := (optimum p q d (hu.trans hpu) (hv.trans hqv)
               ((add_nonneg hu hv).trans hd)).1 u v hF
  exact le_min ((pow_le_pow_left₀ (add_nonneg a b) (add_le_add a' b') 2).trans e)
      (pow_le_pow_left₀ (add_nonneg a b) t 2)

/-- For any coherence budget c, there is a smaller branch weight e
    giving exactly c^2 = e*(s-e), bounded by both physical branch weights. -/
theorem root (p q c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : c^2 ≤ p*q) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ p ∧ e ≤ q ∧ e*(p+q-e)=c^2 := by
  let D := (p+q)^2-4*c^2
  have le : (p-q)^2 ≤ D := by unfold D; linarith only [hc]
  have s : Real.sqrt D ^2 = D := Real.sq_sqrt ((sq_nonneg _).trans le)
  have u := Real.sqrt_nonneg D
  have w : Real.sqrt D ≤ p+q := by
    have m : D ≤ (p+q)^2 := by unfold D; linarith [sq_nonneg c]
    nlinarith only [s,m,u,hp,hq]
  have z : |p-q| ≤ Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt le
  obtain ⟨a,b⟩ := abs_le.mp z
  refine ⟨(p+q-Real.sqrt D)/2,by linarith,by linarith,by linarith,?_⟩
  unfold D at *
  linarith only [s]

theorem split_weights (p q e : ℝ) (hp : e ≤ p) (hq : e ≤ q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t*e + (1-t)*(p+q-e) = p ∧ t*(p+q-e) + (1-t)*e = q := by
  by_cases z : p+q-2*e=0
  · refine ⟨0,le_rfl,zero_le_one,by linarith,by linarith⟩
  have h : 0 < p+q-2*e := lt_of_le_of_ne (by linarith) (Ne.symm z)
  let t := (q-e)/(p+q-2*e)
  have lo : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq) h.le
  have hi : t ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have m : t*(p+q-2*e)=q-e := div_mul_cancel₀ _ z
  exact ⟨t,lo,hi,by linarith only [m],by linarith only [m]⟩

/-- With the split of the previous lemma, the attainable pure-sector
    gain is exactly the smaller of the two universal upper bounds. -/
theorem sharp_split (p q e d : ℝ) (hp : e ≤ p) (hq : e ≤ q) :
    peak e (p+q-e) d = min (peak p q d) (e*(p+q-e)) := by
  have eq : min e (p+q-e) = e := min_eq_left (by linarith)
  unfold peak
  rw [eq]
  by_cases b : d ≤ e
  · rw [if_pos b, if_pos (le_min (b.trans hp) (b.trans hq))]
    have k := mul_nonneg (sub_nonneg.mpr b)
      (show 0 ≤ p+q-e-d by linarith)
    rw [min_eq_left (by linarith only [k] : d*(p+q-d) ≤ e*(p+q-e))]
    ring
  rw [if_neg b]
  by_cases h : d ≤ min p q
  · rw [if_pos h]
    have t := le_min_iff.mp h
    have k := mul_nonneg (sub_nonneg.mpr (le_of_not_ge b))
      (show 0 ≤ p+q-e-d by linarith)
    exact (min_eq_right (by linarith only [k])).symm
  · rw [if_neg h]
    have k := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
    exact (min_eq_right (by linarith only [k])).symm

#print axioms bound_at_cost
#print axioms ceiling
#print axioms budget
#print axioms zero_record_error
#print axioms attain_budget
#print axioms attain_ceiling
#print axioms optimum
#print axioms joint_bound
#print axioms root
#print axioms split_weights
#print axioms sharp_split
end ExteriorWitness
