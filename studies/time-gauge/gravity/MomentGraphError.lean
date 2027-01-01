import MomentGraphWords

/-! # Taylor errors on a moving polynomial input

Compare the cutoff word to the transformed word at the same Mellin
stage. The exact polynomial commutator formula propagates this difference
using only three Taylor cutoffs, at k, k−1 and k−2. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130
open Order Order.Family


abbrev jointFilter : Filter (ℕ × ℕ) := (atTop : Filter ℕ) ×ˢ atTop

def phaseError (F : Taylor.Phase) (z : Q) (L M : Op) (w : Wave) (k : ℕ) : ℂ :=
  (L (Taylor.cutoff F w k)).val z - Complex.exp (F.value z) * (M w).val z

def Tracks (F : Taylor.Phase) (α : ℂ) (z : Q) (L M : Op) : Prop :=
  ∀ ⦃p : ℕ → Wave⦄, p ∈ tower invariantRatio →
    Tendsto (fun i : ℕ × ℕ =>
      phaseError F z L M (sumWave (approximants α i.1) p) i.2) jointFilter (𝓝 0)

variable (F : Taylor.Phase) (z : Q)

theorem cutoff_factor (w : Wave) (k : ℕ) :
    (Taylor.cutoff F w k).val z = (Taylor.cutoff F seed k).val z * w.val z := by
  simp only [Taylor.cutoff,Taylor.term,Submodule.coe_sum,Finset.sum_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Taylor.pow_value,seed_apply,
    mul_one,Finset.sum_mul,mul_assoc]

theorem Tracks.unit (α : ℂ) {z : Q} (hz : ShapeTime.Regular z) : Tracks F α z 1 1 := by
  intro p hp
  have f := Taylor.limit F seed z
  rw [seed_apply,mul_one] at f
  have h := ((f.comp (tendsto_snd (f := (atTop : Filter ℕ)))).sub
    (tendsto_const_nhds (x := Complex.exp (F.value z)))).mul
    ((sumWave_limit α hp hz).comp tendsto_fst)
  simp only [sub_self,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,phaseError,Module.End.one_apply,sub_mul]
  rw [cutoff_factor F z (sumWave _ p)]

theorem phaseError_append (L M A : Op)
    (h : br (br (br A F.op) F.op) F.op = 0) (w : Wave) (k : ℕ) :
    phaseError F z (L*A) (M * Taylor.transform F.op A) w (k+2) =
      phaseError F z L M (A w) (k+2) +
      phaseError F z L M (br A F.op w) (k+1) +
      (1/2:ℂ) * phaseError F z L M (br (br A F.op) F.op w) k := by
  simp only [phaseError,Module.End.mul_apply,Taylor.through F A w h,Taylor.transform,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,w_add,w_smul]
  ring

private theorem lower_cutoff (r : ℕ) :
    Tendsto (fun i : ℕ × ℕ => (i.1,i.2-2+r)) jointFilter jointFilter :=
  tendsto_fst.prodMk (((tendsto_add_atTop_nat r).comp (tendsto_sub_atTop_nat 2)).comp tendsto_snd)

variable {F z} {α : ℂ} {L M A : Op}

theorem Tracks.append (g : Tracks F α z L M)
    (ha : Preserves (tower invariantRatio) A)
    (hf : Preserves (tower invariantRatio) F.op)
    (h : br (br (br A F.op) F.op) F.op = 0) :
    Tracks F α z (L*A) (M * Taylor.transform F.op A) := by
  intro p hp
  have u := g (ha hp)
  have v := (g ((ha.bracket hf) hp)).comp (lower_cutoff 1)
  have w := (g (((ha.bracket hf).bracket hf) hp)).comp (lower_cutoff 0)
  have s := (u.add v).add (w.const_mul (1/2))
  rw [mul_zero,zero_add,zero_add] at s
  refine s.congr' ?_
  have large : ∀ᶠ i : ℕ × ℕ in jointFilter, 2 ≤ i.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 2)
  filter_upwards [large] with i hi
  have e := phaseError_append F z L M A h (sumWave (approximants α i.1) p) (i.2-2)
  rw [Nat.sub_add_cancel hi,sumWave_act,sumWave_act,sumWave_act] at e
  exact e.symm

#print axioms cutoff_factor
#print axioms Tracks.unit
#print axioms phaseError_append
#print axioms Tracks.append
end ADM.Quantum.Response.Mellin
