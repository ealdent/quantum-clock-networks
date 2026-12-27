import Frontiers.path_capacity.extensions.SelectedModel

/-! The smallest useful half-gap at the required success rate, with a harmless convention at zero motion. The inverse cosine branch is entered only when the level spacing binds. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {l q x : ℝ}

/-- The shorter of the full discrimination length and the available length
will be used for l. The zero-motion model has one active level. -/
def step (l q : ℝ) :=
  if l = 0 then π/2 else if q*(1+cos l) ≤ 1 then l else arccos (1/q-1)

theorem clipped (h : 0 < l) (v : l ≤ π/2) (p : 0 < q) (u : q ≤ 1)
    (k : 1 < q*(1+cos l)) :
    l < arccos (1/q-1) ∧ arccos (1/q-1) ≤ π/2 ∧
      q*(1+cos (arccos (1/q-1))) = 1 := by
  have z : 0 ≤ 1/q-1 := sub_nonneg.mpr ((le_div_iff₀ p).mpr (by simpa using u))
  have a : 1/q-1 < cos l := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ p]
    linarith only [k]
  have t := cos_arccos (by linarith : -1 ≤ 1/q-1) (a.le.trans (cos_le_one _))
  refine ⟨?_,arccos_le_pi_div_two.mpr z,?_⟩
  · by_contra! b
    have r := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _)
      (show l ≤ π by linarith) b
    linarith only [r,t,a]
  rw [t]
  field_simp
  ring

structure Valid (l q x : ℝ) : Prop where
  pos : 0 < x
  hi : x ≤ π/2
  length : l ≤ x
  prepare : q*(1+cos x) ≤ 1
  optimal : x = l ∨ l = 0 ∨ 1 ≤ q*(1+cos x)

theorem valid (lo : 0 ≤ l) (hi : l ≤ π/2) (p : 0 < q) (u : q ≤ 1) :
    Valid l q (step l q) := by
  unfold step
  split_ifs with a b
  · exact ⟨pi_div_two_pos,le_rfl,hi,by simpa using u,Or.inr (Or.inl a)⟩
  · exact ⟨lt_of_le_of_ne lo (Ne.symm a),hi,le_rfl,b,Or.inl rfl⟩
  obtain ⟨m,g,f⟩ := clipped (lt_of_le_of_ne lo (Ne.symm a)) hi p u (lt_of_not_ge b)
  exact ⟨lo.trans_lt m,g,m.le,f.le,Or.inr (Or.inr f.ge)⟩

theorem at_boundary (h : 0 < x) (v : x ≤ π/2) (p : 0 < q)
    (n : 0 < l) (b : l ≤ x) (a : q*(1+cos x) = 1) : step l q = x := by
  rw [step,if_neg n.ne']
  rcases b.eq_or_lt with rfl|s
  · exact if_pos a.le
  have t : cos x < cos l := strictAntiOn_cos ⟨n.le,by linarith⟩ ⟨h.le,by linarith⟩ s
  have k : 1 < q*(1+cos l) := a.ge.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_left t 1) p)
  rw [if_neg (not_le.mpr k)]
  have w : 1/q-1 = cos x := by
    rw [sub_eq_iff_eq_add,div_eq_iff p.ne']
    linarith
  rw [w,arccos_cos h.le (by linarith)]

end
end ChosenDate
