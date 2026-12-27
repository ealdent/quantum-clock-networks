import Direction.Bounds

-- ClockOddLagFilter.lean

/-!
An elementary finite moment test. Multiply by linear factors to eliminate all unwanted frequencies. The bound counts distinct locations with nonzero coefficients.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

def moment (p f : X → ℝ) (n : ℕ) := ∑ i, p i * (f i)^n

def active (p f : X → ℝ) := (univ.filter fun i => p i ≠ 0).image f

theorem size (p f : X → ℝ) : (active p f).card ≤ Fintype.card X :=
  card_image_le.trans (card_le_univ _)

theorem eliminate (h : ∀ j < n, moment p f j = 0) (b : k+s.card < n) :
    ∑ i, p i * (f i)^k * ∏ r ∈ s, (f i-r) = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty,mul_one]
    exact h _ (by simpa using b)
  | @insert r s c ih =>
    rw [card_insert_of_notMem c] at b
    have e (i : X) :
        p i * (f i)^k * ∏ v ∈ insert r s, (f i-v) =
        p i * (f i)^(k+1) * (∏ v ∈ s, (f i-v)) -
        r * (p i * (f i)^k * (∏ v ∈ s, (f i-v))) := by
      rw [prod_insert c,pow_succ]
      ring
    simp only [e,sum_sub_distrib,← mul_sum,ih (show k+1+s.card < n by omega),
      ih (show k+s.card < n by omega),mul_zero,sub_zero]

theorem isolate (h : ∀ j < (active p f).card, moment p f j = 0) (a : ℝ) :
    ∑ i with f i = a, p i = 0 := by
  by_cases u : a ∈ active p f
  · let t := (active p f).erase a
    have e : 0+t.card < (active p f).card := by
      have b := card_pos.mpr (show (active p f).Nonempty from ⟨a,u⟩)
      unfold t
      rw [zero_add,card_erase_of_mem u]
      omega
    have z : (∏ r ∈ t, (a-r)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun r y => sub_ne_zero.mpr (mem_erase.mp y).1.symm)
    apply mul_right_cancel₀ z
    rw [zero_mul,sum_mul,sum_filter]
    refine Eq.trans ?_ (eliminate h e)
    apply sum_congr rfl
    intro i _
    by_cases y : f i=a
    · simp [y]
    by_cases w : p i=0
    · simp [y,w]
    have l : f i ∈ t := mem_erase.mpr ⟨y,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩⟩
    rw [if_neg y,prod_eq_zero l (by simp),mul_zero]
  apply sum_eq_zero
  intro i y
  by_contra e
  exact u (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,(mem_filter.mp y).2⟩)

end ClockNetwork.OddLag
end

-- ClockOddLagPairs.lean

/-!
Define symmetry by total weight at opposite frequencies. This treats all degeneracies and zero weights together, without matching eigenvectors individually.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

def mass (p f : X → ℝ) (a : ℝ) := ∑ i with f i=a, p i
def Symmetric (p f : X → ℝ) := ∀ a, mass p f a = mass p f (-a)

def radii (p f : X → ℝ) := active (fun i => p i * f i) (fun i => f i ^ 2)

theorem reduce (p f : X → ℝ) (k : ℕ) :
    moment p f (2*k+1) = moment (fun i => p i * f i) (fun i => f i ^ 2) k := by
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← pow_mul,pow_succ]
  ring

theorem pair (p f : X → ℝ) (a : ℝ) :
    (∑ i with f i^2 = a^2, p i * f i) = (mass p f a - mass p f (-a)) * a := by
  simp only [mass,sum_filter,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases n : a=0
  · simp [n]
    intro h
    simp [h]
  by_cases r : f i = a
  · rw [r,if_pos rfl,if_pos rfl,if_neg (by intro h; apply n; linarith),sub_zero]
  by_cases t : f i = -a
  · rw [if_neg r,if_pos t,t,neg_sq,if_pos rfl]
    ring
  rw [if_neg (mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨r,t⟩)),
    if_neg r,if_neg t,sub_zero,zero_mul]

theorem symmetric (h : ∀ k < (radii p f).card, moment p f (2*k+1) = 0) :
    Symmetric p f := by
  simp only [reduce,radii] at h
  intro a
  by_cases g : a=0
  · simp [g]
  have e := isolate h (a^2)
  rw [pair] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right g)

end ClockNetwork.OddLag
end

-- ClockOddLagReflection.lean

/-!
A symmetric weighted spectrum is unchanged by reflection against any test function. In particular all odd moments vanish, so the finite test is an equivalence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

variable {M : Type} [AddCommGroup M] [Module ℝ M]

theorem collect (p f : X → ℝ) (g : ℝ → M) (h : ∀ i ∈ univ, f i ∈ s) :
    ∑ i, p i • g (f i) = ∑ a ∈ s, mass p f a • g a := by
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro a _
  rw [mass,sum_smul]
  exact sum_congr rfl fun _ e => by rw [(mem_filter.mp e).2]

theorem reflected (h : Symmetric p f) (g : ℝ → M) :
    ∑ i, p i • g (f i) = ∑ i, p i • g (-f i) := by
  let s := univ.image f ∪ univ.image (-f)
  have b (i : X) (_ : i ∈ univ) : f i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have c (i : X) (_ : i ∈ univ) : (-f) i ∈ s :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rw [collect p f g b]
  refine Eq.trans ?_ (collect p (-f) g c).symm
  apply sum_congr rfl
  intro a _
  rw [h a]
  simp [mass,neg_eq_iff_eq_neg]

theorem odd_zero (h : Symmetric p f) (k : ℕ) : moment p f (2*k+1) = 0 := by
  have r := reflected h (fun y => y^(2*k+1))
  simp only [smul_eq_mul,pow_succ _ (2*k),pow_mul,neg_sq,mul_neg,sum_neg_distrib] at r
  simp only [moment,pow_succ _ (2*k),pow_mul]
  linarith

theorem test :
    Symmetric p f ↔ ∀ k < (radii p f).card, moment p f (2*k+1) = 0 :=
  ⟨fun h k _ => odd_zero h k,symmetric⟩

end ClockNetwork.OddLag
end

-- ClockOddLagOrder.lean

/-!
Center the levels. In the asymmetric case a first nonzero odd moment exists, with order between 3 and twice the number of occupied radii minus one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

def mean (p f : X → ℝ) := ∑ i, p i * f i
def center (p f : X → ℝ) (i : X) := f i - mean p f
def Centered (p f : X → ℝ) := moment p f 1 = 0

theorem centered (f : X → ℝ) (h : ∑ i, p i = 1) : Centered p (center p f) := by
  simp only [Centered,moment,center,pow_one,mul_sub,sum_sub_distrib,← sum_mul,h,one_mul,
    mean,sub_self]

structure First (p f : X → ℝ) (k : ℕ) : Prop where
  vanish : ∀ j < k, moment p f (2*j+1) = 0
  nonzero : moment p f (2*k+1) ≠ 0

theorem first : ¬ Symmetric p f ↔ ∃ k, First p f k := by
  constructor
  · intro g
    have t : ∃ k, moment p f (2*k+1) ≠ 0 := by
      by_contra! e
      exact g (symmetric (fun k _ => e k))
    exact ⟨Nat.find t,fun j b => not_not.mp (Nat.find_min t b),Nat.find_spec t⟩
  rintro ⟨k,h⟩ e
  exact h.nonzero (odd_zero e k)

theorem determinate (h : First p f k) (g : First p f m) : k=m := by
  rcases lt_trichotomy k m with b|e|b
  · exact (h.nonzero (g.vanish _ b)).elim
  · exact e
  exact (g.nonzero (h.vanish _ b)).elim

theorem bound (h : First p f k) : k < (radii p f).card := by
  by_contra! b
  exact first.mpr ⟨k,h⟩ (symmetric (fun j r => h.vanish j (lt_of_lt_of_le r b)))

theorem range (h : First p f k) (e : Centered p f) :
    1 ≤ k ∧ 2*k+1 < 2*(radii p f).card ∧ 2*k+1 < 2*Fintype.card X := by
  have w : k ≠ 0 := by
    intro q
    subst k
    exact h.nonzero e
  have j := bound h
  have t : (radii p f).card ≤ Fintype.card X := size _ _
  omega

end ClockNetwork.OddLag
end

-- ClockOddLagWave.lean

/-!
The characteristic function of the weighted levels. Centering multiplies it by a linear phase. A symmetric spectrum has a real characteristic function, even with degenerate levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology

def wave (p f : X → ℝ) (t : ℝ) := ∑ i, (p i:ℂ) * spin (f i * t)
def phase (p f : X → ℝ) (t : ℝ) := spin (mean p f * t)

theorem zero (h : ∑ i, p i = 1) (f : X → ℝ) : wave p f 0 = 1 := by
  simp only [wave,mul_zero,spin,rotation,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    ← Complex.ofReal_sum,h,Complex.ofReal_one]

theorem continuous (p f : X → ℝ) : Continuous (wave p f) := by
  unfold wave spin rotation
  fun_prop

theorem negative (p f : X → ℝ) (t : ℝ) : wave p f (-t) = conj (wave p f t) := by
  simp only [wave,mul_neg,map_sum,map_mul,Complex.conj_ofReal,ToneRead.conj_spin]

theorem real (h : Symmetric p f) (t : ℝ) : conj (wave p f t) = wave p f t := by
  have k := reflected h (fun y => spin (y*t))
  simp only [Complex.real_smul,neg_mul] at k
  simp only [wave,map_sum,map_mul,Complex.conj_ofReal,ToneRead.conj_spin]
  exact k.symm

theorem centered_wave (p f : X → ℝ) (t : ℝ) :
    wave p f t = phase p f t * wave p (center p f) t := by
  rw [wave,wave,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,phase,← ToneRead.add,center,sub_mul,add_sub_cancel]

theorem unit_phase (p f : X → ℝ) (t : ℝ) : Complex.normSq (phase p f t) = 1 := by
  rw [phase,Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]

theorem increment (p f : X → ℝ) (u v : ℝ) :
    phase p f (v-u) = conj (phase p f u) * phase p f v := by
  rw [phase,phase,phase,ToneRead.conj_spin,← ToneRead.add,sub_eq_neg_add,mul_add,mul_neg]

end ClockNetwork.OddLag
end

-- ClockOddLagSpectrum.lean

/-!
The relevant spectrum is the input's occupation law in the clock eigenbasis. Each overlap depends only on the difference of the real delay labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}

def weight (C : Model U) (x : X → ℂ) (i : X) : ℝ := Complex.normSq ((C.Vᴴ *ᵥ x) i)

theorem nonnegative (C : Model U) (x : X → ℂ) (i : X) : 0 ≤ weight C x i :=
  Complex.normSq_nonneg _

theorem normalized (C : Model U) (e : dot x x = 1) : ∑ i, weight C x i = 1 := by
  have h := (preserve (CycleMaximum.dual C.valid) x x).trans e
  rw [dot_self,Complex.ofReal_eq_one] at h
  exact h

theorem coordinate (C : Model U) (x : X → ℂ) (t : ℝ) (i : X) :
    (C.Vᴴ *ᵥ drive C t *ᵥ x) i = spin (C.F i*t) * (C.Vᴴ *ᵥ x) i := by
  rw [Matrix.mulVec_mulVec,UnitaryClock.transport,← Matrix.mulVec_mulVec,
    UnitaryClock.phases,Matrix.mulVec_diagonal]

theorem overlap (C : Model U) (x : X → ℂ) (u v : ℝ) :
    dot (drive C u *ᵥ x) (drive C v *ᵥ x) = wave (weight C x) C.F (v-u) := by
  rw [← preserve (CycleMaximum.dual C.valid),dot,wave]
  apply sum_congr rfl
  intro i _
  rw [coordinate,coordinate,map_mul,ToneRead.conj_spin,weight,
    Complex.normSq_eq_conj_mul_self,sub_eq_neg_add,mul_add,mul_neg,ToneRead.add]
  ring

omit [Fintype I] in
theorem dates (C : Model U) (x : X → ℂ) (d : I → ℝ) (i j : I) :
    dot (ShellSign.list C x d i) (ShellSign.list C x d j) =
      wave (weight C x) C.F (d j-d i) := overlap ..

end ClockNetwork.OddLag
end

-- ClockOddLagSilent.lean

/-!
Reflection symmetry about the mean produces one explicit phase correction for all real dates. It rules out any guaranteed direction signal, even on an irregular schedule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}
open Filter Topology
open UnitaryClock (Model drive)
variable {U : Mat X} {C : Model U} {x : X → ℂ} {d : I → ℝ}

def Balanced (C : Model U) (x : X → ℂ) :=
  Symmetric (weight C x) (center (weight C x) C.F)

def correction (p f : X → ℝ) (t : ℝ) := (phase p f t)^2

theorem adjusted (h : Symmetric p (center p f)) (u v : ℝ) :
    wave p f (v-u) = conj (correction p f u) * correction p f v *
      wave p f (-v- -u) := by
  have e : phase p f (v-u) ^ 2 = conj (correction p f u) * correction p f v := by
    rw [increment,mul_pow,correction,correction,map_pow]
  rw [← e,show -v- -u = -(v-u) by ring,negative,centered_wave p f (v-u),map_mul,
    real h,pow_two,← mul_assoc _ (conj _),mul_assoc (phase p f (v-u)) _ (conj _),
    Complex.mul_conj,unit_phase,Complex.ofReal_one,mul_one]

omit [Fintype I] in
theorem compatible (h : Balanced C x) (d : I → ℝ) :
    Compatible (ShellSign.list C x d) (ShellSign.list C x (-d))
      (correction (weight C x) C.F ∘ d) := by
  constructor
  · intro i
    rw [Function.comp_apply,correction,map_pow,unit_phase,one_pow]
  intro i j
  rw [dates,dates]
  exact adjusted h _ _

theorem silent (h : Balanced C x) (e : dot x x = 1) (d : I → ℝ) :
    ¬ ShellSign.Detectable C x d (-d) := by
  rw [ShellSign.detectable C e]
  exact RayFrame.excludes (RayFrame.align (compatible h d))

theorem no_detector (h : Balanced C x) (e : dot x x = 1) (d : I → ℝ) (t : ℝ)
    (M : Operator (I → X × X)) :
    ∃ W, ShellSign.Allowed (UnitaryClock.total C) W ∧
      ShellSign.outcome C x d (-d) M t W ≤ 1/2 :=
  ShellSign.obstruction e (silent h e d) t M

end ClockNetwork.OddLag
end
