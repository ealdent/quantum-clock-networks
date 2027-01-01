import SplitSqueezeGenerator
import SplitPeak

/-! # The highest Wick degree is independent of the displacement -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


variable {ι A : Type} [Ring A] [Algebra ℂ A] {K : ℕ} {P : Block ι}

private def selected (G : List ι → A) (k : ℕ) (Q : Block ι) : A :=
  ∑ i ∈ Q.terms, if (Q.w i).length = k then (Q.c i : ℂ) • G (Q.w i) else 0

private theorem selected_cons (G : List ι → A) (k : ℕ) (z : ι → ℝ) (a : ι) (l : List ι) :
    selected G (k+1) (affineWord z 1 (a::l)) =
      (z a:ℂ) • selected G (k+1) (affineWord z 1 l) +
        selected (fun m => G (a::m)) k (affineWord z 1 l) := by
  simp [selected, affineWord, Block.plus, Block.scale, prefixBlock, Finset.sum_disjSum,
    Finset.smul_sum, smul_ite, smul_smul]

private theorem selected_word (z : ι → ℝ) (l : List ι) (G : List ι → A)
    (hk : l.length ≤ K) :
    selected G K (affineWord z 1 l) = if l.length = K then G l else 0 := by
  induction l generalizing K G with
  | nil => simp [selected, affineWord, Block.atom]
  | cons a l ih =>
    cases K with
    | zero => simp at hk
    | succ k =>
      have h : l.length ≤ k := Nat.le_of_succ_le_succ hk
      rw [selected_cons, ih G (h.trans (Nat.le_succ k)), if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h)),
        smul_zero, zero_add, ih _ h]
      simp only [List.length_cons, Nat.succ.injEq]

theorem top_component (h : P.On (fun l => l.length ≤ K)) (z : ι → ℝ) (F : Family ι A) :
    (FlatPair.degree z K P).wick F = (ofLength K P).wick F := by
  simp only [FlatPair.degree, ofLength, affineBlock, Block.collect, Block.scale, Block.wick,
    Finset.sum_filter, Finset.sum_sigma, Complex.ofReal_mul, mul_smul]
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  have he := congrArg ((P.c i : ℂ) • ·) (selected_word z (P.w i) F.W (h i hi hc))
  simpa only [selected, Finset.smul_sum, smul_ite, smul_zero] using he

theorem top_wick (h : P.On (fun l => l.length = K)) (z : ι → ℝ) (F : Family ι A) :
    (FlatPair.degree z K P).wick F = P.wick F := by
  rw [top_component (h.mono fun _ he => he.le)]
  simp only [ofLength, Block.wick, Finset.sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [if_pos (h i hi hc)]

theorem above_wick (h : P.On (fun l => l.length < K)) (z : ι → ℝ) (F : Family ι A) :
    (FlatPair.degree z K P).wick F = 0 := by
  rw [top_component (h.mono fun _ he => he.le)]
  simp only [ofLength, Block.wick, Finset.sum_filter]
  refine sum_eq_zero fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [if_neg (h i hi hc).ne]

theorem band_ten (r : ℝ) (x : Cell n) :
    (band n r 10 x).wick (Fock n) =
      ((count n : ℂ)⁻¹ * (r : ℂ)^2) • (expand n kinetic x).wick (Fock n) := by
  have h := (Peak.kinetic_support n x).mono fun _ hl => hl.1
  have k : (expand n potential x).On (fun l => l.length < 10) :=
    (on_degree (Cost.potential_degree x)).mono fun _ hl => hl.trans_lt (by decide)
  rw [band, Block.wick_scale, Block.wick_plus, Block.wick_scale, top_wick h, above_wick k,
    add_zero, smul_smul, Complex.ofReal_inv, Complex.ofReal_pow]

#print axioms top_component
#print axioms top_wick
#print axioms above_wick
#print axioms band_ten

end ADM.Split.Squeeze
