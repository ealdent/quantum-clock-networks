import TorusGravitonJointPositive

/-! # A finite joint detector on the physical gravitational Hilbert space

Only commutation of the two observables is needed for compatibility.
Both marginals are operator equalities, valid on all input vectors.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Joint
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq ev_real Positive)
open scoped InnerProductSpace ComplexConjugate
variable {K L A : End} {m : ℕ} {x : Hilbert} {y z C ε : ℝ}
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Finset

abbrev Outcome (m : ℕ) := Fin (m+1) × Fin (m+1)

/-- Use both commuting effects on the same state. -/
def measurement (K L : End) (m : ℕ) (p : Outcome m) : End :=
  Sample.measurement K m p.1 * Sample.measurement L m p.2

theorem commute_first (hKL : Commute K L) (m : ℕ) (k : Fin (m+1)) :
    Commute (Sample.measurement K m k) L :=
  (effect_comm hKL.symm m k.val).symm

theorem commute (hKL : Commute K L) (m : ℕ) (k j : Fin (m+1)) :
    Commute (Sample.measurement K m k) (Sample.measurement L m j) :=
  effect_comm (commute_first hKL m k) m j.val

private theorem product_sa {R : Type} [Ring R] [StarRing R] {a b : R} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) (hc : Commute a b) : IsSelfAdjoint (a*b) := by
  unfold IsSelfAdjoint
  rw [star_mul,show star a = a from ha,show star b = b from hb,hc.eq]

theorem selfadjoint (hK : IsSelfAdjoint K) (hL : IsSelfAdjoint L)
    (hKL : Commute K L) (m : ℕ) (p : Outcome m) :
    IsSelfAdjoint (measurement K L m p) :=
  product_sa (R:=End) (Sample.effect_sa hK m p.1.val) (Sample.effect_sa hL m p.2.val)
    (commute hKL m p.1 p.2)

theorem positive (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (m : ℕ) (p : Outcome m) : Positive (measurement K L m p) :=
  positive_effect (Sample.effect_pos hK nK m p.1.val) hL nL
    (commute_first hKL m p.1) m p.2.val

theorem marginal_first (K L : End) (m : ℕ) (k : Fin (m+1)) :
    ∑ j, measurement K L m (k,j) = Sample.measurement K m k := by
  simp only [measurement,Sample.measurement,← Finset.mul_sum,Sample.total,mul_one]

theorem marginal_second (K L : End) (m : ℕ) (j : Fin (m+1)) :
    ∑ k, measurement K L m (k,j) = Sample.measurement L m j := by
  simp only [measurement,Sample.measurement,← Finset.sum_mul,Sample.total,one_mul]

theorem total (K L : End) (m : ℕ) : ∑ p, measurement K L m p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [marginal_first]
  exact Sample.total K m

/-- The detector can be used with its two natural indices or as a single
indexed POVM on a finite type with (m+1)² elements. -/
theorem povm (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L) (m : ℕ) :
    Sample.IsPOVM (fun i : Fin ((m+1)*(m+1)) =>
      measurement K L m (finProdFinEquiv.symm i)) := by
  refine ⟨fun _ => selfadjoint hK hL hKL m _, fun _ => positive hK nK hL nL hKL m _, ?_⟩
  exact (Equiv.sum_comp finProdFinEquiv.symm (measurement K L m)).trans (total K L m)

def prob (K L : End) (m : ℕ) (x : Hilbert) (p : Outcome m) : ℝ :=
  ev x (measurement K L m p)

theorem born (K L : End) (m : ℕ) (x : Hilbert) (p : Outcome m) :
    prob K L m x p = (⟪x,measurement K L m p x⟫_ℂ).re := rfl

theorem prob_nonneg (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (m : ℕ) (x : Hilbert) (p : Outcome m) : 0 ≤ prob K L m x p :=
  positive hK nK hL nL hKL m p x

theorem prob_first (K L : End) (m : ℕ) (x : Hilbert) (k : Fin (m+1)) :
    ∑ j, prob K L m x (k,j) = Sample.prob K m x k := by
  unfold prob
  rw [← map_sum,marginal_first]
  rfl

theorem prob_second (K L : End) (m : ℕ) (x : Hilbert) (j : Fin (m+1)) :
    ∑ k, prob K L m x (k,j) = Sample.prob L m x j := by
  unfold prob
  rw [← map_sum,marginal_second]
  rfl

theorem prob_sum (K L : End) (m : ℕ) (x : Hilbert) :
    ∑ p, prob K L m x p = ‖x‖ ^ 2 := by
  unfold prob
  rw [← map_sum,total,Sample.ev_one]

def event (K L : End) (m : ℕ) (S : Finset (Outcome m)) : End :=
  ∑ p ∈ S, measurement K L m p

theorem event_born (K L : End) (m : ℕ) (x : Hilbert) (S : Finset (Outcome m)) :
    ev x (event K L m S) = ∑ p ∈ S, prob K L m x p := by
  unfold event
  rw [map_sum]
  rfl

private theorem sum_sa {R ι : Type} [Ring R] [StarRing R] (s : Finset ι)
    (a : ι → R) (ha : ∀ i, IsSelfAdjoint (a i)) : IsSelfAdjoint (∑ i ∈ s, a i) := by
  unfold IsSelfAdjoint
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => ha i

theorem event_sa (hK : IsSelfAdjoint K) (hL : IsSelfAdjoint L)
    (hKL : Commute K L) (m : ℕ) (S : Finset (Outcome m)) :
    IsSelfAdjoint (event K L m S) :=
  sum_sa (R:=End) S (measurement K L m) (selfadjoint hK hL hKL m)

theorem event_mono (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L) (x : Hilbert)
    {S T : Finset (Outcome m)} (h : S ⊆ T) :
    ev x (event K L m S) ≤ ev x (event K L m T) := by
  rw [event_born,event_born]
  exact sum_le_sum_of_subset_of_nonneg h fun p _ _ => prob_nonneg hK nK hL nL hKL m x p

theorem event_range (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (m : ℕ) (x : Hilbert) (S : Finset (Outcome m)) :
    ev x (event K L m S) ∈ Set.Icc 0 (‖x‖ ^ 2) := by
  constructor
  · rw [event_born]
    exact sum_nonneg fun p _ => prob_nonneg hK nK hL nL hKL m x p
  · exact (event_mono hK nK hL nL hKL x (subset_univ S)).trans_eq
      ((event_born K L m x univ).trans (prob_sum K L m x))

#print axioms povm
#print axioms marginal_first
#print axioms marginal_second
#print axioms event_mono
#print axioms event_range

end ADM.Quantum.Osgood.Pair.Joint
