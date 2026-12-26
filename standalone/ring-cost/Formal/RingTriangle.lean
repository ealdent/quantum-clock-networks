import Formal.RingUncovered

/-!
At three sites the last cube vertex is the second constant.
Parity now fixes the two amplitudes to be equal in a regular row.
Shuffle the three singleton inputs locally so the first copy becomes
all zero. The *other two* physical inputs must then have too much
combined weight. This gives a different proof from the transpose path.
-/
noncomputable section
namespace RingTriangle
open RingMissing RingStation RingGraph RingObservation RingTensor RingProduct
open RingCube RingForest RingParity RingUncovered RingLimit RingGap RingAffine
open RingRows RingGram

abbrev K := Input (Fin 0)
variable {E : Type} [Fintype E] [DecidableEq E] {R : RingHaar.Ring E}
    {X : Links E (Fin 0)} {g : E → Three} {p : Three ≃ E}

omit [Fintype E] [DecidableEq E] in
theorem missing (R : RingHaar.Ring E) (X : Links E (Fin 0)) (p : Three ≃ E) :
    ∃ g, Blind R X p g := by
  have h (i : E) : ∃ j, i ≠ p j ∧ R.next.symm i ≠ p j := by
    have d : ({p.symm i,p.symm (R.next.symm i)} : Finset Three).card <
        Fintype.card Three := Finset.card_le_two.trans_lt (by decide)
    obtain ⟨j,_,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (d.trans_eq Finset.card_univ.symm)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    exact ⟨j,fun e => ne.1 (by rw [e,Equiv.symm_apply_apply]),
      fun e => ne.2 (by rw [e,Equiv.symm_apply_apply])⟩
  choose g d using h
  exact ⟨g,fun k => k.elim0,d⟩

theorem singleton_eq {b : Finset E → ℂ} (p : Three ≃ E)
    (eq : ∀ s, response b s = central b) (i : Three) : b {p i} = central b := by
  have n : Fintype.card E = 3 := (Fintype.card_congr p).symm.trans (by decide)
  have d : ({p i} : Finset E) ≠ Finset.univ :=
    (Finset.card_lt_iff_ne_univ _).mp (by simp [n])
  simpa [response,d] using eq {p i}

theorem regular {b : Finset E → ℂ} (par : Parity p b) (nz : central b ≠ 0)
    (eq : ∀ s, response b s = central b) : 2 * ‖b ∅‖^2 = ‖central b‖^2 := by
  have n : Fintype.card E = 3 := (Fintype.card_congr p).symm.trans (by decide)
  have two (i j : E) : b {i,j} = central b := by
    have d : ({i,j} : Finset E) ≠ Finset.univ := (Finset.card_lt_iff_ne_univ _).mp
      (Finset.card_le_two.trans_lt (by omega))
    simpa [response,d] using eq {i,j}
  have all : ({p 0,p 1,p 2} : Finset E) = Finset.univ := by
    ext i
    obtain ⟨j,rfl⟩ := p.surjective i
    fin_cases j <;> simp
  have d := par false
  rw [Fin.prod_univ_four,Fin.prod_univ_four] at d
  change b ∅ * b {p 0,p 1} * b {p 0,p 2} * b {p 1,p 2} =
    b {p 0} * b {p 1} * b {p 2} * b {p 0,p 1,p 2} at d
  rw [all,two,two,two,singleton_eq p eq,singleton_eq p eq,singleton_eq p eq,
    mul_comm _ (b Finset.univ),← mul_assoc,← mul_assoc] at d
  have e := mul_right_cancel₀ nz (mul_right_cancel₀ nz (mul_right_cancel₀ nz d))
  have f : rootTwo * central b = 2 * b ∅ := by
    rw [central,mul_div_cancel₀ _ rootTwo_ne,← e,two_mul]
  have y := congrArg (fun z : ℂ => ‖z‖^2) f
  simp only [norm_mul,mul_pow,rootTwo,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at y
  norm_num at y
  linarith

def shuffle (R : RingHaar.Ring E) (X : Links E (Fin 0)) (p : Three ≃ E)
    (g : E → Three) (k : Three) (i : E) : K :=
  atSite R X {p (Equiv.swap 0 (g i) k)} 0 i

omit [Fintype E] in
theorem first (w : Blind R X p g) : shuffle R X p g 0 = atSite R X ∅ 0 := by
  funext i
  simp only [shuffle,Equiv.swap_apply_left,atSite]
  simp [value,(w.absent i).1,(w.absent i).2]

def amplitude (v : Rows E K) (f : E → K) := ∏ i, v i (f i)

theorem simple (R : RingHaar.Ring E) (X : Links E (Fin 0)) (v : Rows E K) (s : Finset E) :
    signal (basis R X) v s = amplitude v (atSite R X s 0) := by
  have n : Fintype.card (Aux (Fin 0)) = 1 := Fintype.card_unique
  simp only [signal,reduceBra,coeff,n,Nat.cast_one,div_one,Real.sqrt_one,Complex.ofReal_one,
    one_mul,Fintype.sum_unique]
  exact congrArg (fun f => amplitude v (atSite R X s f)) (Subsingleton.elim _ _)

theorem triple (R : RingHaar.Ring E) (X : Links E (Fin 0)) (p : Three ≃ E) (g : E → Three) (v : Rows E K) :
    (∏ k, amplitude v (shuffle R X p g k)) = ∏ k, signal (basis R X) v {p k} := by
  simp only [simple,amplitude]
  rw [Finset.prod_comm,Finset.prod_comm (γ := Three)]
  apply Finset.prod_congr rfl
  intro i _
  exact Equiv.prod_comp (Equiv.swap 0 (g i)) (fun k => v i (atSite R X {p k} 0 i))

theorem strong {a s t q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 0 < q)
    (ha : 2 * a = q) (eq : a * s * t = q * q * q) : 5/2 * q ≤ s + t := by
  have m : s * t = 2 * q^2 := by
    apply mul_left_cancel₀ hq.ne'
    calc
      _ = (2*a) * (s*t) := by rw [ha]
      _ = 2 * (a*s*t) := by ring
      _ = _ := by rw [eq]; ring
  by_contra! d
  nlinarith [mul_lt_mul_of_pos_right d (show 0 < (5/2)*q + (s+t) by positivity),
    sq_nonneg (s-t)]

def excess (R : RingHaar.Ring E) (X : Links E (Fin 0)) (p : Three ≃ E)
    (g : E → Three) (v : Rows E K) :=
  5/2 * ‖central (signal (basis R X) v)‖^2 -
    (‖amplitude v (shuffle R X p g 1)‖^2 + ‖amplitude v (shuffle R X p g 2)‖^2)

theorem flat (w : Blind R X p g) (v : Rows E K)
    (h : residual (signal (basis R X) v) = 0) : excess R X p g v ≤ 0 := by
  let b := signal (basis R X) v
  have eq (s) : response b s = central b := by
    have d := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ‖response b i - central b‖)).mp h s (Finset.mem_univ _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp d))
  unfold excess
  apply sub_nonpos.mpr
  by_cases nz : central b = 0
  · unfold b at nz
    rw [nz,norm_zero]
    nlinarith [sq_nonneg ‖amplitude v (shuffle R X p g 1)‖,
      sq_nonneg ‖amplitude v (shuffle R X p g 2)‖]
  apply strong (sq_nonneg _) (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr nz))
    (regular (cube w v) nz eq)
  have d := triple R X p g v
  change _ = ∏ k, b {p k} at d
  rw [Fin.prod_univ_three,Fin.prod_univ_three,first w,← simple] at d
  simp_rw [singleton_eq p eq] at d
  have y := congrArg (fun z : ℂ => ‖z‖^2) d
  simp only [norm_mul] at y
  simp only [mul_pow] at y
  exact y

end RingTriangle
