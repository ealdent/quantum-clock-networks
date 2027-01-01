import SplitRepeat
import SplitEnergyExact

/-! # The double contraction of momentum times position is symmetric -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset
open SplitADM
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- The difference between the operator commutator and its single contraction. -/
def residual (F : Family ι A) (P Q : Block ι) : A :=
  P.wick F * Q.wick F - Q.wick F * P.wick F - first F P Q

theorem exact_iff_residual (F : Family ι A) (P Q : Block ι) :
    Exact F P Q ↔ residual F P Q = 0 := sub_eq_zero.symm

theorem residual_collect (F : Family ι A) (S : Finset α) (f : α → Block ι) (Q : Block ι) :
    residual F (Block.collect S f) Q = ∑ i ∈ S, residual F (f i) Q := by
  rw [residual,Block.wick_collect,Finset.sum_mul,Finset.mul_sum]
  simp only [residual,first,
    Block.collect,Finset.sum_sigma,Finset.sum_sub_distrib]

theorem residual_scale (F : Family ι A) (P : Block ι) (a : ℝ) (Q : Block ι) :
    residual F (P.scale a) Q = (a:ℂ) • residual F P Q := by
  have he : first F (P.scale a) Q = (a:ℂ) • first F P Q := by
    simp [first,Block.scale,Finset.smul_sum,mul_assoc,smul_smul]
  rw [residual,residual,Block.wick_scale,he,smul_mul_assoc,mul_smul_comm,smul_sub,smul_sub]

def wordError (F : Family ι A) (l m : List ι) : A :=
  F.W l * F.W m - F.W m * F.W l - F.single l m

def testedWord (F : Family ι A) (l : List ι) (Q : Block ι) : A :=
  ∑ j ∈ Q.terms, (Q.c j:ℂ) • wordError F l (Q.w j)

theorem residual_words (F : Family ι A) (P Q : Block ι) :
    residual F P Q = ∑ i ∈ P.terms, (P.c i:ℂ) • testedWord F (P.w i) Q := by
  unfold residual first Block.wick
  rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,
    testedWord,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [wordError,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_smul,mul_comm (Q.c j:ℂ),smul_smul,smul_sub,smul_sub]

private theorem crossed (c : ℂ) (d e f g : ι → ℂ) (w : List ι → A) (m : List ι)
    (hd : ∀ a, d a = c * e a) (hf : ∀ a, f a = c * g a) :
    SplitWick.contract d (SplitWick.contract g w) m =
      SplitWick.contract f (SplitWick.contract e w) m := by
  have he : SplitWick.contract d (SplitWick.contract g w) m =
      c • SplitWick.contract e (SplitWick.contract g w) m := by
    simp only [SplitWick.contract,hd,mul_smul,slots_smul]
  have hg : SplitWick.contract f (SplitWick.contract e w) m =
      c • SplitWick.contract g (SplitWick.contract e w) m := by
    simp only [SplitWick.contract,hf,mul_smul,slots_smul]
  rw [he,hg,contract_comm]

private theorem fock_phase [DecidableEq κ] (s : Site n) (i : κ) (a : Addr n κ) :
    (W.system n κ).C (s,i,true) a = -Complex.I * (W.system n κ).C (s,i,false) a ∧
    (W.system n κ).C a (s,i,true) = Complex.I * (W.system n κ).C a (s,i,false) := by
  rcases a with ⟨t,j,_|_⟩ <;>
    by_cases h : s = t <;> by_cases g : i = j <;>
    simp [W.system,Grid.C,h,g,Ne.symm,←mul_assoc,Complex.I_mul_I]

theorem word_exchange [DecidableEq κ] (s t : Site n) (i j : κ) (m : List (Addr n κ)) :
    wordError (W.system n κ) [(s,i,true),(t,j,false)] m =
      wordError (W.system n κ) [(t,j,true),(s,i,false)] m := by
  let F := W.system n κ
  rw [wordError,wordError,Family.quadratic,Family.quadratic,add_sub_cancel_left,
    add_sub_cancel_left]
  exact congrArg₂ (· - ·)
    (crossed (-Complex.I) (F.C (s,i,true)) (F.C (s,i,false))
      (F.C (t,j,true)) (F.C (t,j,false)) F.W m
      (fun a => (fock_phase s i a).1) (fun a => (fock_phase t j a).1))
    (crossed Complex.I (flip F.C (s,i,true)) (flip F.C (s,i,false))
      (flip F.C (t,j,true)) (flip F.C (t,j,false)) F.W m
      (fun a => (fock_phase s i a).2) (fun a => (fock_phase t j a).2))

theorem tested_exchange [DecidableEq κ] (s t : Site n) (i j : κ) (Q : Chart n κ) :
    testedWord (W.system n κ) [(s,i,true),(t,j,false)] Q =
      testedWord (W.system n κ) [(t,j,true),(s,i,false)] Q := by
  unfold testedWord
  exact sum_congr rfl fun _ _ => congrArg _ (word_exchange s t i j _)

#print axioms exact_iff_residual
#print axioms residual_collect
#print axioms residual_scale
#print axioms residual_words
#print axioms word_exchange
#print axioms tested_exchange
end ADM.Split.Repeat
