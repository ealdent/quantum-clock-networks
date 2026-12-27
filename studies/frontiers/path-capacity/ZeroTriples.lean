import Frontiers.path_capacity.extensions.CosineDates

/-! Three occupied energies span at least 8π/3 per window. If one pair is closer than 4π/3, the span is at least 3π. -/
namespace ClockStationary
open Real Finset
noncomputable section
namespace Dates
variable {K : Type} [Fintype K] (A : Dates K)

theorem harmonic {u : ℝ} (hu : A.zero u) (h : A.zero (2*u))
    (hp : 0 < u) : 4/3 ≤ u := by
  by_contra! hz
  let m := cos (u * (π / 2))
  have b : -(1/2) < m := by
    rw [← cos_pi_div_three, ← cos_pi_sub]
    apply cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    nlinarith [pi_pos]
  have l (k) : m ≤ cos (u * A.y k) :=
    cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hp.le (A.lo k))
      (by nlinarith [pi_pos]) (mul_le_mul_of_nonneg_left (A.hi k) hp.le)
  have p (k) : A.w k * cos (2*u * A.y k) ≤
      2*(1+m) * (A.w k * cos (u * A.y k)) - A.w k * (2*m+1) := by
    rw [mul_assoc 2,cos_two_mul]
    have c := mul_nonneg (sub_nonneg.mpr (l k)) (sub_nonneg.mpr (cos_le_one (u * A.y k)))
    nlinarith only [mul_nonneg (A.pos k).le c]
  have f := sum_le_sum (s := univ) (fun k _ => p k)
  unfold zero at hu h
  rw [h,sum_sub_distrib,← Finset.mul_sum,hu,A.average] at f
  linarith

/-- If both consecutive gaps are at most two they must coincide
and their double must also be a zero. -/
theorem adjacent {u v : ℝ} (pu : 0 < u) (pv : 0 < v) (hu : A.zero u)
    (hv : A.zero v) (h : A.zero (u+v)) :
    3 ≤ u+v ∨ (4/3 ≤ u ∧ 4/3 ≤ v) := by
  have bu := A.spacing pu hu
  have bv := A.spacing pv hv
  rcases le_or_gt 3 (u+v) with yes|small
  · exact .inl yes
  rcases lt_trichotomy u v with a|rfl|a
  · exact (A.decrease pu hu hv a (by linarith)).elim
  · rw [← two_mul] at h
    exact .inr ⟨A.harmonic hu h pu,A.harmonic hu h pu⟩
  exact (A.decrease pv hv hu a (by linarith)).elim

theorem sorted {a b c r : ℝ} (ha : |a| ≤ r) (hc : |c| ≤ r)
    (p : a < b) (q : b < c)
    (u : A.zero (b-a)) (v : A.zero (c-b)) (w : A.zero (c-a)) :
    3/2 ≤ r ∨ (4/3 ≤ r ∧ 4/3 ≤ |a-b| ∧ 4/3 ≤ |a-c| ∧ 4/3 ≤ |b-c|) := by
  rw [show c-a = b-a+(c-b) by ring] at w
  rcases A.adjacent (sub_pos.mpr p) (sub_pos.mpr q) u v w with bnd|⟨l,m⟩
  · exact .inl (by linarith [(abs_le.mp ha).1,(abs_le.mp hc).2])
  right
  rw [abs_of_neg (sub_neg.mpr p),abs_of_neg (sub_neg.mpr (p.trans q)),
    abs_of_neg (sub_neg.mpr q)]
  exact ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hc).2],by linarith,by linarith,by linarith⟩

end Dates

end
end ClockStationary
