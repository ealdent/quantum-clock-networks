import GowdySingleResource

/-! # A strict finite number cutoff for the physical preparation

Each active harmonic carries at most `r²` quanta, split evenly between
the two circular polarizations. No other site carries any occupation.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical

def block (S : Finset ℕ) (r : ℝ) : Set Balanced :=
  {w | ∀ i, (w.val i).1 = (w.val i).2 ∧ (i ∉ S → w.val i = 0) ∧
    (Circular.count (w.val i):ℝ) ≤ r^2}

theorem block_finite (S : Finset ℕ) (r : ℝ) : (block S r).Finite := by
  let code : block S r → S → Fin (⌊r^2⌋₊+1) := fun w i =>
    ⟨(w.val.val i).1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_floor (w.property i).2.2))⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective code ?_
  intro v w e
  apply Subtype.ext
  apply Subtype.ext
  ext i
  · by_cases h : i ∈ S
    · exact congrArg Fin.val (congrFun e ⟨i,h⟩)
    rw [(v.property i).2.1 h,(w.property i).2.1 h]
  · rw [←(v.property i).1,←(w.property i).1]
    by_cases h : i ∈ S
    · exact congrArg Fin.val (congrFun e ⟨i,h⟩)
    rw [(v.property i).2.1 h,(w.property i).2.1 h]

def cap (S : Finset ℕ) (r : ℝ) :=
  ∑ w ∈ (block_finite S r).toFinset, ⟪fixedBasis w,prepared S r⟫_ℂ • fixedBasis w

theorem cap_inner (S : Finset ℕ) (r : ℝ) (w : Balanced) :
    ⟪fixedBasis w,cap S r⟫_ℂ =
      if w ∈ block S r then ⟪fixedBasis w,prepared S r⟫_ℂ else 0 := by
  rw [cap,inner_sum]
  simp only [inner_smul_right,orthonormal_iff_ite.mp fixedBasis.orthonormal,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Set.Finite.mem_toFinset]

def tailMoment (S : Finset ℕ) (r : ℝ) (i : ℕ) (w : Balanced) :=
  ((Circular.count (w.val i):ℝ)/r^2-1/2)^2 * launchMass S r w

theorem tail_cost (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (w : Balanced) :
    ‖⟪fixedBasis w,prepared S r - cap S r⟫_ℂ‖^2 ≤ 4 * ∑ i ∈ S, tailMoment S r i w := by
  have hn (i : ℕ) : 0 ≤ tailMoment S r i w :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs := Finset.sum_nonneg (s:=S) (fun i _ => hn i)
  rw [inner_sub_right,cap_inner]
  by_cases hw : w ∈ block S r
  · rw [if_pos hw,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [if_neg hw,sub_zero]
  change launchMass S r w ≤ _
  by_cases h : launchMass S r w = 0
  · rw [h]
    positivity
  have hsupp := launch_support S r w h
  have he : ∃ i ∈ S, r^2 < (Circular.count (w.val i):ℝ) := by
    by_contra! he
    apply hw
    intro i
    refine ⟨(hsupp i).1,(hsupp i).2,?_⟩
    by_cases hi : i ∈ S
    · exact he i hi
    rw [(hsupp i).2 hi]
    simpa [Circular.count] using sq_nonneg r
  obtain ⟨i,hi,hc⟩ := he
  have hp := zero_lt_one.trans_le hr
  have hl := (one_lt_div (by positivity : 0 < r^2)).mpr hc
  have hb : 1 ≤ 4 * ((Circular.count (w.val i):ℝ)/r^2 - 1/2)^2 := by
    nlinarith only [hl,sq_nonneg ((Circular.count (w.val i):ℝ)/r^2 - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun i => tailMoment S r i w) (fun j _ => hn j) hi) (by norm_num : (0:ℝ) ≤ 4))
  change launchMass S r w ≤ 4 * (((Circular.count (w.val i):ℝ)/r^2-1/2)^2 * launchMass S r w)
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hb

#print axioms block_finite
#print axioms tail_cost

/-- No independence assumption on occupations is needed. -/
theorem cap_error (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ‖prepared S r - cap S r‖^2 ≤ 4*S.card/r^2 := by
  let e (i : ℕ) := ∑' w, tailMoment S r i w
  have hm (i : ℕ) (hi : i ∈ S) :
      HasSum (tailMoment S r i) (e i) ∧ e i ≤ 1/r^2 := by
    obtain ⟨x,hx,hb⟩ := launch_concentration hi hr
    have he : e i = x := hx.tsum_eq
    rw [he]
    exact ⟨hx,hb⟩
  have h := hasSum_sum (f:=tailMoment S r) (s:=S) (a:=e) (fun i hi => (hm i hi).1)
  refine (hasSum_le (tail_cost S hr) (Coordinates.norm_sq fixedBasis _) (h.mul_left 4)).trans ?_
  have hs := Finset.sum_le_sum (s:=S) (fun i hi => (hm i hi).2)
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms cap_error

end ADM.Gowdy.Single
