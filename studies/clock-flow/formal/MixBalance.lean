import ClockFlow.MixSparse

/-! Reach a balanced ray by doubling a smaller probability until
half is available. All controls have algebraic formulas. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

theorem tune (h : column C v) (n : i≠j) {t : ℝ} (a : 0 < mass v j*mass v i)
    (b : 0 ≤ t) (k : t ≤ 4*(mass v j*mass v i)) (l : thin v i j) :
    ∃ U, Made C U ∧ thin (fun r => U r i) i j ∧
      Complex.normSq (U j i) = t ∧ (∀ r, r≠i → r≠j → Fixed U r) := by
  obtain ⟨z,r,g⟩ := to_mass a b k
  refine ⟨_,h.turn r,?_,?_,fun t p q => shift_fixed v z (l t p q)⟩
  · intro y p q
    simp [shift_entry,p,l y p q]
  rw [shifted_mass n.symm,mul_assoc,g]

def weight (C : Kit I) (i j : I) (p : ℝ) :=
  ∃ v, column C v ∧ thin v i j ∧ mass v j = p

theorem boost {p : ℝ} (h : weight C i j p) (n : i≠j) (q : 0 < p) (s : p ≤ 1/2) :
    weight C i j (min (1/2) (2*p)) := by
  obtain ⟨v,u,k,rfl⟩ := h
  have d := thin_sum u n k
  obtain ⟨U,a,f,w,_⟩ := tune u n (t:=min (1/2) (2*mass v j))
    (mul_pos q (by linarith)) (by positivity)
    ((min_le_right _ _).trans (by nlinarith)) k
  exact ⟨_,⟨_,i,a,fun _ => rfl⟩,f,w⟩

theorem balanced (h : together C i j) (n : i≠j) : weight C i j (1/2) := by
  obtain ⟨x,r,t,w,s⟩ := thin_pair h n
  obtain ⟨v,u,_,a,b,d⟩ := concentrate r n t w
  let p := mass v j
  have e : 0 < p := pos.mpr a
  have l : p ≤ 1/2 := by unfold p; linarith [u.pair_bound n]
  have k : weight C i j p := ⟨v,u,fun m f g => d _ (s m f g),rfl⟩
  by_contra z
  have grow (m : ℕ) : ∃ q : ℝ, weight C i j q ∧ (m+1:ℝ)*p ≤ q ∧ q ≤ 1/2 := by
    induction m with
    | zero => exact ⟨p,k,by simp,l⟩
    | succ m ih =>
      obtain ⟨q,g,r,s⟩ := ih
      have j0 : p ≤ q := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
      have f := boost g n (e.trans_le j0) s
      have y : 2*q<1/2 := lt_of_not_ge fun x => z (by rwa [min_eq_left x] at f)
      rw [min_eq_right y.le] at f
      exact ⟨_,f,by push_cast; linarith,y.le⟩
  obtain ⟨m,p0⟩ := exists_nat_gt (1/(2*p))
  obtain ⟨_,_,u0,v0⟩ := grow m
  nlinarith [(div_lt_iff₀ (show 0<2*p by positivity)).mp p0]

end ClockFlow.Mixing
