import Formal.RingFrames

/-!
Orthogonality for the finite quarter-turn receiver. We keep all N
phase labels, permitting four equivalent copies of each relative
phase. Word characters are orthogonal except for the two constants.
-/
noncomputable section
namespace RingQuarter
open RingHaar RingFourier RingTensor
open scoped ComplexConjugate

def quarter : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
def angle : Four → Circle := ![1,quarter,quarter^2,quarter^3]

theorem order_four : quarter^4 = 1 := by
  apply Circle.ext
  change Complex.I ^ 4 = 1
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Complex.I_sq,neg_sq,one_pow]

theorem turn (x : Four) : angle (x+1) = quarter * angle x := by
  fin_cases x
  · exact (mul_one _).symm
  · exact pow_two _
  · exact pow_succ' _ 2
  · exact order_four.symm.trans (pow_succ' _ 3)

theorem detects {n : ℤ} (lo : -2 ≤ n) (hi : n ≤ 2) (ne : n ≠ 0) : quarter^n ≠ 1 := by
  have a : quarter ≠ 1 := by
    intro h
    have q : Complex.I = 1 := congrArg Subtype.val h
    simpa using congrArg Complex.im q
  have d : quarter^2 ≠ 1 := by
    intro h
    have q : Complex.I^2 = 1 := congrArg Subtype.val h
    rw [Complex.I_sq] at q
    norm_num at q
  have cases : n = -2 ∨ n = -1 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> simp [zpow_neg,zpow_ofNat,a,d]

variable {E : Type} [Fintype E] [DecidableEq E] (R : RingHaar.Ring E)

abbrev Phase (E : Type) := E → Four
def point (r : Phase E) (i : E) := angle (r i)
def bump (i j : E) : Four := if j = i then 1 else 0
def unitAt (i j : E) : Circle := if j = i then quarter else 1

omit [Fintype E] in
theorem shift (r : Phase E) (i : E) : point (r + bump i) = unitAt i * point r := by
  funext j
  by_cases h : j = i <;> simp [point,bump,unitAt,h,turn]

omit [DecidableEq E] in
theorem variation (g : E → ℤ) (h : ¬∀ i j, g i = g j) :
    ∃ i, g i - g (R.next.symm i) ≠ 0 := by
  by_contra! d
  apply h
  intro i j
  obtain ⟨n,rfl⟩ := R.cyclic i j
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',sub_eq_zero.mp (d (R.next (R.next^[n] i))),
      Equiv.symm_apply_apply]
    exact ih

theorem vanish (g : E → ℤ) (limits : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (h : ¬∀ i j, g i = g j) :
    ∑ r : Phase E, (harmonic R g (point r) : ℂ) = 0 := by
  obtain ⟨i,d⟩ := variation R g h
  have ne : harmonic R g (unitAt i) ≠ 1 := by
    rw [harmonic_station,Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      (by intro j _ hj; simp [unitAt,hj])]
    have a := limits i
    have b := limits (R.next.symm i)
    simp only [unitAt,if_true]
    exact detects (by omega) (by omega) d
  have diff : (harmonic R g (unitAt i) : ℂ) ≠ 1 := fun eq => ne (Circle.ext eq)
  have eq := Equiv.sum_comp (Equiv.addRight (bump i))
    (fun r => (harmonic R g (point r) : ℂ))
  simp only [Equiv.coe_addRight,shift,harmonic_mul,Circle.coe_mul,← Finset.mul_sum] at eq
  exact (mul_eq_zero.mp (show ((harmonic R g (unitAt i) : ℂ) - 1) *
    (∑ r : Phase E, (harmonic R g (point r) : ℂ)) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr diff)

def collision (s t : Finset E) := s = t ∨ (s = ∅ ∧ t = Finset.univ) ∨
  (s = Finset.univ ∧ t = ∅)

theorem distinct {s t : Finset E} (ne : ¬collision s t) :
    ¬∀ i j, bit t i - bit s i = bit t j - bit s j := by
  intro h
  have dif : ∃ i, (i ∈ s ∧ i ∉ t) ∨ (i ∈ t ∧ i ∉ s) := by
    by_contra! eq
    exact ne (.inl (Finset.ext (fun i => by specialize eq i; tauto)))
  obtain ⟨i,di⟩ := dif
  rcases di with ⟨a,b⟩|⟨a,b⟩
  · apply ne
    right; right
    have f (j : E) : j ∈ s ∧ j ∉ t := by
      have d := h j i
      by_cases q : j ∈ s <;> by_cases r : j ∈ t <;> simp [bit,a,b,q,r] at d ⊢
    exact ⟨Finset.eq_univ_of_forall fun j => (f j).1,Finset.eq_empty_of_forall_notMem fun j => (f j).2⟩
  · apply ne
    right; left
    have f (j : E) : j ∈ t ∧ j ∉ s := by
      have d := h j i
      by_cases q : j ∈ s <;> by_cases r : j ∈ t <;> simp [bit,a,b,q,r] at d ⊢
    exact ⟨Finset.eq_empty_of_forall_notMem fun j => (f j).2,Finset.eq_univ_of_forall fun j => (f j).1⟩

def phase (R : RingHaar.Ring E) (r : Phase E) (s : Finset E) : ℂ := carrier R s (point r)

omit [Fintype E] [DecidableEq E] in
theorem phase_norm (r : Phase E) (s : Finset E) : ‖phase R r s‖ = 1 := Circle.norm_coe _

omit [Fintype E] [DecidableEq E] in
theorem phase_zero (r : Phase E) : phase R r ∅ = 1 := by simp [phase,carrier_zero]

omit [DecidableEq E] in
theorem phase_full (r : Phase E) : phase R r Finset.univ = 1 := by
  simp [phase,carrier,RingHaar.closure]

theorem orthogonal {s t : Finset E} (ne : ¬collision s t) :
    ∑ r, conj (phase R r s) * phase R r t = 0 := by
  let g (i : E) := bit t i - bit s i
  have lim (i : E) : -1 ≤ g i ∧ g i ≤ 1 := by unfold g bit; split_ifs <;> omega
  have eq (r : Phase E) : conj (phase R r s) * phase R r t = (harmonic R g (point r) : ℂ) := by
    have inv : harmonic R g (point r) = (harmonic R (bit s) (point r))⁻¹ *
        harmonic R (bit t) (point r) := by
      simp only [harmonic,g,zpow_sub,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
      exact mul_comm _ _
    rw [inv,character,character,Circle.coe_mul,Circle.coe_inv_eq_conj]
    rfl
  simp only [eq,vanish R g lim (distinct ne)]

end RingQuarter
