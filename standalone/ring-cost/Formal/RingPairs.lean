import Formal.RingLaboratory

/-!
Start in the occupation basis, before reversing the second sensor
label. The state is a product of independent pair amplitudes and
station phases. Prove that changing labels preserves the complete
adaptive experiment, then identify its exact word expansion.
-/
noncomputable section
namespace RingPairs
open RingStation RingObservation RingGraph RingPhysical RingLaboratory RingGram
open RingProduct RingTensor RingHaar Matrix

variable {E K L : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] (R : RingHaar.Ring E) (X : Links E L)

def changeBasis (e : K ≃ K) (ψ : Ensemble E K) : Ensemble E K :=
  fun z f => ψ z (e ∘ f)

omit [Fintype E] [DecidableEq K] in
theorem action (e : K ≃ K) (ψ : Ensemble E K) (a : E) (B : Mat K) :
    localAction a (B.submatrix e e) (changeBasis e ψ) =
      changeBasis e (localAction a B ψ) := by
  funext z y
  simp only [changeBasis,localAction,submatrix_apply,Function.comp_update,Function.comp_apply]
  exact e.sum_comp (fun k => B (e (y a)) k * ψ z (Function.update (e ∘ y) a k))

theorem relabel (e : K ≃ K) {ψ : Ensemble E K} {x : E → ℝ} (h : Experiment R ψ x) :
    Experiment R (changeBasis e ψ) x := by
  induction h with
  | report ψ U =>
    have eq : scored R (changeBasis e ψ) U = scored R ψ U := by
      have s (z : E → Circle) : ∑ y, ‖changeBasis e ψ z y‖^2 = ∑ y, ‖ψ z y‖^2 :=
        (Equiv.arrowCongr (Equiv.refl E) e).sum_comp (fun y => ‖ψ z y‖^2)
      funext i
      simp only [scored,s]
    rw [← eq]
    exact Experiment.report _ _
  | measure a B complete _ ih =>
    apply Experiment.measure a (fun i => (B i).submatrix e e)
    · simp only [gram,conjTranspose_submatrix,submatrix_mul_equiv]
      rw [← submatrix_one_equiv e,← complete]
      ext i j
      simp only [Matrix.sum_apply,submatrix_apply,gram]
    intro i
    rw [action]
    exact ih i

/-- Amplitudes of (|10⟩ + |01⟩)/√2 and (|00⟩ + |11⟩)/√2. -/
def probe (x y : Bit) : ℝ := if x.val + y.val = 1 then coeff Bit else 0
def bell (x y : Bit) : ℝ := if x = y then coeff Bit else 0

/-- Occupation basis. The factors are the probes, isolated Bell pairs,
    unused slots in state zero, and the phase on each sensor excitation. -/
def input : Ensemble E (Input L) := fun z f =>
  ↑((∏ i, probe (f i).1.1 (f (R.next i)).1.2) *
    (∏ l, bell ((f (X l).1).2 l) ((f (X l).2).2 l)) *
    ∏ i, ∏ l, if hit X i l ∨ (f i).2 l = 0 then (1 : ℝ) else 0) *
    (↑(∏ i, z i ^ ((f i).1.1.val + (f i).1.2.val)) : ℂ)

def flip (k : Input L) : Input L := ((k.1.1,1 - k.1.2),k.2)

omit [Fintype L] [DecidableEq L] in
theorem twice : Function.Involutive (flip (L := L)) := by
  intro k
  simp [flip]

def reverseBit (L : Type) : Input L ≃ Input L := (twice (L := L)).toPerm

theorem valid (x y : Bit) : x.val + (1 - y : Bit).val = 1 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

def agrees (f : E → Input L) :=
  (∀ i, (f i).1.1 = (f (R.next i)).1.2) ∧
  (∀ l, (f (X l).1).2 l = (f (X l).2).2 l) ∧
  ∀ i l, hit X i l ∨ (f i).2 l = 0

omit [Fintype L] [DecidableEq L] in
theorem support (f : E → Input L) :
    agrees R X f ↔ ∃ k, basis R X k = f := by
  constructor
  · rintro ⟨p,b,d⟩
    let s := Finset.univ.filter fun i => (f i).1.1 = 1
    have v (i : E) : value s i = (f i).1.1 := by
      simp only [value,s,Finset.mem_filter,Finset.mem_univ,true_and]
      generalize (f i).1.1 = a
      fin_cases a <;> decide
    refine ⟨(s,fun l => (f (X l).1).2 l),?_⟩
    funext i
    change atSite R X s _ i = _
    refine Prod.ext (Prod.ext (v i) ?_) ?_
    · simpa only [atSite,v,Equiv.apply_symm_apply] using (v (R.next.symm i)).trans (p (R.next.symm i))
    funext l
    simp only [atSite]
    by_cases h : hit X i l
    · rw [if_pos h]
      rcases h with e | e
      · rw [e]
      · rw [b l,e]
    exact (if_neg h).trans ((d i l).resolve_left h).symm
  rintro ⟨⟨s,u⟩,rfl⟩
  change agrees R X (atSite R X s u)
  refine ⟨fun i => ?_, fun l => ?_,fun i l => ?_⟩
  · simp [atSite]
  · simp [atSite,hit]
  by_cases h : hit X i l
  · exact Or.inl h
  exact Or.inr (if_neg h)

theorem occ (x : Bit) : (1 - x : Bit).val = 1 - x.val := by
  fin_cases x <;> decide

theorem expand : changeBasis (reverseBit L) (input R X) = state R X := by
  funext z f
  have r (i : E) : (reverseBit L ∘ f) i = flip (f i) := rfl
  simp only [changeBasis,input,r,flip,probe,bell,valid]
  by_cases h : agrees R X f
  · obtain ⟨k,hk⟩ := (support R X f).mp h
    have a : (∏ i, if (f i).1.1 = (f (R.next i)).1.2 then coeff Bit else 0) =
        ∏ _ : E, coeff Bit := Finset.prod_ite_of_true (fun i _ => h.1 i) _ _
    have b : (∏ l, if (f (X l).1).2 l = (f (X l).2).2 l then coeff Bit else 0) =
        ∏ _ : L, coeff Bit := Finset.prod_ite_of_true (fun l _ => h.2.1 l) _ _
    have d (i : E) (l : L) : (if hit X i l ∨ (f i).2 l = 0 then (1 : ℝ) else 0) = 1 :=
      if_pos (h.2.2 i l)
    simp only [a,b,d,Finset.prod_const_one,mul_one,state,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp only [hk,if_true,mul_one,phaseProduct,excitations,occ]
    · intro j _ ne
      rw [if_neg (fun eq => ne ((basis R X).injective (eq.symm.trans hk.symm))),mul_zero]
    exact fun h' => (h' (Finset.mem_univ _)).elim
  have no : ¬ ∃ k, basis R X k = f := mt (support R X f).mpr h
  have nn (k) : f ≠ basis R X k := fun e => no ⟨k,e.symm⟩
  simp only [state,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,if_neg (nn _),
    mul_zero,Finset.sum_const_zero]
  unfold agrees at h
  push Not at h
  by_cases hp : ∀ i, (f i).1.1 = (f (R.next i)).1.2
  · by_cases hb : ∀ l, (f (X l).1).2 l = (f (X l).2).2 l
    · obtain ⟨i,l,n,w⟩ := h hp hb
      have pad : (∏ j, ∏ m, if hit X j m ∨ (f j).2 m = 0 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ l)
          (if_neg (not_or.mpr ⟨n,w⟩)))
      rw [pad,mul_zero,Complex.ofReal_zero,zero_mul]
    push Not at hb
    obtain ⟨l,ne⟩ := hb
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg ne),mul_zero,zero_mul,
      Complex.ofReal_zero,zero_mul]
  push Not at hp
  obtain ⟨i,ne⟩ := hp
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne),zero_mul,zero_mul,
    Complex.ofReal_zero,zero_mul]

theorem normalized (z : E → Circle) :
    ∑ f, ‖input R X z f‖ ^ 2 = 1 := by
  have eq := RingPhysical.normalized R X z
  rw [← expand] at eq
  exact ((Equiv.arrowCongr (Equiv.refl E) (reverseBit L)).sum_comp
    (fun f => ‖input R X z f‖ ^ 2)).symm.trans eq

theorem equivalent {x : E → ℝ} :
    Experiment R (input R X) x ↔ Experiment R (state R X) x := by
  rw [← expand]
  refine ⟨relabel R _,fun h => ?_⟩
  have b : changeBasis (reverseBit L) (changeBasis (reverseBit L) (input R X)) =
      input R X := by
    funext z f
    have d : reverseBit L ∘ (reverseBit L ∘ f) = f := funext fun i => twice (f i)
    rw [changeBasis,changeBasis,d]
  exact b ▸ relabel R (reverseBit L) h

end RingPairs
