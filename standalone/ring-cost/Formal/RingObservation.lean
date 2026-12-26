import Formal.RingAffine
import Formal.RingCosine
import Formal.RingKraus

/-!
The ungrouped physical experiment. A basis is an injective assignment of
a sensing word and an auxiliary computational string to station inputs.
The auxiliary string superposition is normalized and uniform. All sites
have the same input alphabet after padding with unused local registers.
-/
noncomputable section
namespace RingObservation
open RingAffine RingProduct RingGap RingForest RingRows RingGram RingHaar RingCosine
open Matrix
open scoped ComplexOrder MatrixOrder

abbrev Basis (E J K : Type*) := Finset E × J ↪ (E → K)
abbrev Rows (E K : Type*) := E → K → ℂ

def rank {E K : Type*} (v : Rows E K) : States E K := fun i => pureBlock (v i)

variable {E J K V : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]

def reference (E K : Type*) [Fintype K] [DecidableEq K] : States E K :=
  fun _ => (1 / (Fintype.card K : ℝ)) • 1

def base (E K : Type*) [Fintype E] [Fintype K] := (1 / (Fintype.card K : ℝ))^Fintype.card E

theorem base_ok (E K : Type*) [Fintype E] [Fintype K] [Nonempty K] :
    0 < base E K ∧ base E K ≤ 1 := by
  have d : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  unfold base
  exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr d)⟩

def sectorWeight (M : Mat (Finset E)) (s : Finset E) :=
  if s = ∅ ∨ s = Finset.univ then
    ((M ∅ ∅).re + (M ∅ Finset.univ).re + (M Finset.univ ∅).re +
      (M Finset.univ Finset.univ).re) / 2
  else (M s s).re

omit [Nonempty E] in
theorem sectorWeight_mix (M N : Mat (Finset E)) (t : ℝ) (s : Finset E) :
    sectorWeight (mix t M N) s = mix t (sectorWeight M s) (sectorWeight N s) := by
  simp only [sectorWeight,mix,Matrix.add_apply,Matrix.smul_apply,Complex.add_re,Complex.smul_re,
    smul_eq_mul]
  split <;> ring

theorem sectorWeight_ref (r : ℝ) (s : Finset E) : sectorWeight (r • (1 : Mat (Finset E))) s = r := by
  have h : (Finset.univ : Finset E) ≠ ∅ := Finset.univ_nonempty.ne_empty
  simp [sectorWeight,h,Ne.symm h,Complex.real_smul]

omit [Nonempty E] in
theorem sectorWeight_pure (b : Finset E → ℂ) (s : Finset E) :
    sectorWeight (pureBlock b) s = ‖response b s‖^2 := by
  unfold sectorWeight response
  split
  · have d : ‖rootTwo‖^2 = 2 := by
      rw [rootTwo,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
    rw [central,norm_div,div_pow,d]
    have q := pure_diag (fun _ : Unit => b ∅ + b Finset.univ) ()
    simp only [pure_apply,map_add,mul_add,add_mul,Complex.add_re] at q
    rw [← q]
    simp only [pure_apply]
    ring
  · exact pure_diag _ _

variable (e : Basis E J K)

/-- The actual response bra after contracting every preassigned pair. -/
def signal (v : Rows E K) : Finset E → ℂ := reduceBra e v

def sector (M : States E K) (s : Finset E) := sectorWeight (reduce e M) s

omit [DecidableEq J] [Nonempty E] [Nonempty J] [DecidableEq K] [Nonempty K] [Fintype K] in
theorem sector_separate (s : Finset E) : Separate (fun M => sector e M s) := by
  intro i M N h t
  have d : reduce e (mix t M N) = mix t (reduce e M) (reduce e N) :=
    reduce_separate e (Function.Embedding.refl E) i M N h t
  simp only [sector,d,sectorWeight_mix]

omit [Nonempty K] in
theorem sector_ref (s : Finset E) : sector e (reference E K) s = base E K := by
  unfold sector reference
  rw [reduce_mixed,sectorWeight_ref]
  rfl

omit [DecidableEq J] [Nonempty E] [Nonempty J] [DecidableEq K] [Nonempty K] [Fintype K] in
theorem sector_pure (v : Rows E K) (s : Finset E) :
    sector e (rank v) s = ‖response (signal e v) s‖^2 := by
  unfold sector rank signal
  rw [reduce_pure,sectorWeight_pure]

omit [DecidableEq J] [Nonempty E] [DecidableEq K] [Nonempty K] in
theorem signal_bound {v : Rows E K} (ok : ∀ i, BlockOK (rank v i)) :
    ‖signal e v‖ ≤ 1 := by
  have valid := reduce_ok e ok
  unfold rank at valid
  rw [reduce_pure] at valid
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (RingPure.entries valid)

/-- Input to the all-allocation theorem. A finite or integral history
of normalized local effects starts at the maximally mixed reference.
The leaf score explicitly integrates the actual cosine against product
Haar probability, without any calibration assumption. -/
structure Trial (R : RingHaar.Ring E) (T : History V) (H : V → States E K)
    (s : V → ℝ) (root : V) : Prop where
  process : RingAffine.Process T H
  initial : H root = reference E K
  average : T.Fair s
  last : ∀ i, T.terminal i → ∃ (v : Rows E K) (U : Report E),
    H i = rank v ∧ s i = physical R (signal e v) U (base E K)

def normBudget (M : States E K) := ∑ i, ∑ s ∈ targets i,
  rate i s * (sector e M s + sector e M (s.erase i))

def coeffScore (E K : Type*) [Fintype E] [Fintype K] :=
  2 * RingScore.scale (Fintype.card E) (base E K)

def loss (H : V → States E K) (s : V → ℝ) (i : V) :=
  normBudget e (H i) - coeffScore E K * s i

variable {e} {R : RingHaar.Ring E} {T : History V} {H : V → States E K} {s : V → ℝ} {o : V}

namespace Trial
variable (h : Trial e R T H s o)
include h

omit [Nonempty E] [DecidableEq J] [Nonempty J] [Nonempty K] in
theorem fair_loss : T.Fair (loss e H s) := by
  apply T.sub _ (T.mul _ h.average)
  unfold normBudget
  apply T.sum
  intro i
  apply T.sum
  intro z
  exact T.mul _ (T.add (h.process.fair _ (sector_separate _ _))
    (h.process.fair _ (sector_separate _ _)))

omit [Nonempty K] in
theorem loss_root (many : 2 ≤ Fintype.card E) :
    loss e H s o = coeffScore E K * (RingScore.optimum (Fintype.card E) - s o) := by
  simp only [loss,h.initial,normBudget,sector_ref,← Finset.sum_mul,RingScore.weight_sum many,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,coeffScore,RingScore.scale]
  ring

omit [DecidableEq J] [Nonempty J] in
theorem loss_last (i : V) (hi : T.terminal i) :
    ∃ (v : Rows E K) (U : Report E), H i = rank v ∧ loss e H s i = energy (signal e v) U := by
  obtain ⟨v,U,hv,eq⟩ := h.last i hi
  refine ⟨v,U,hv,?_⟩
  have p := RingScore.scale_pos (Fintype.card_pos (α := E)) (base_ok E K).1
  rw [loss,hv,eq,first_moment,RingScore.leafScore,coeffScore,mul_assoc,mul_div_cancel₀ _ p.ne']
  simp only [normBudget,sector_pure,energy,RingScore.sumScore,RingScore.square,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

end Trial

end RingObservation
