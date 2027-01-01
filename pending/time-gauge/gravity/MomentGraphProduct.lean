import MomentGraphError

/-! # Joint convergence with independent Mellin and Taylor cutoffs -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130
open Order Order.Family


theorem phase_preserves (c a m : ℝ) (Y : L) :
    Preserves (tower Y) (Taylor.phase c a m).op := by
  intro p hp
  simp only [Taylor.phase,Family.act_add,Family.act_scale]
  exact (tower Y).add_mem ((tower Y).add_mem
    ((tower Y).smul_mem _ (tower_mult _ hp)) ((tower Y).smul_mem _ (tower_mult _ hp)))
    ((tower Y).smul_mem _ (tower_mult _ hp))

/-- Recover preservation before conjugation. This uses the vanishing
third commutator, and does not impose a second invariance assumption. -/
theorem raw_preserves {U : Submodule ℂ Family.E} {F A : Op}
    (hf : Preserves U F) (ha : Preserves U (Taylor.transform F A))
    (h : br (br (br A F) F) F = 0) : Preserves U A := by
  let B := Taylor.transform F A
  have e : A = B + (-1:ℂ) • br B F + (1/2:ℂ) • br (br B F) F := by
    simp only [B,Taylor.transform,left_add,left_smul,h,smul_zero,add_zero]
    module
  intro p hp
  rw [e,Family.act_add,Family.act_add,Family.act_scale,Family.act_scale]
  exact U.add_mem (U.add_mem (ha hp) (U.smul_mem _ ((ha.bracket hf) hp)))
    (U.smul_mem _ (((ha.bracket hf).bracket hf) hp))

variable (c a m : ℝ) (α : ℂ) {p : ℕ → Wave} {xs : List Op} {z : Q}

theorem track_word (ht : ∀ A ∈ xs, Twice A)
    (hu : ∀ A ∈ xs, Preserves (tower invariantRatio) (frame c a m A))
    (hz : ShapeTime.Regular z) :
    Tracks (Taylor.phase c a m) α z (Taylor.run id xs) (Taylor.run (frame c a m) xs) := by
  have k (ys : List Op) (t : ∀ A ∈ ys, Twice A)
      (u : ∀ A ∈ ys, Preserves (tower invariantRatio) (frame c a m A))
      (L M : Op) (g : Tracks (Taylor.phase c a m) α z L M) :
      Tracks (Taylor.phase c a m) α z (ys.foldl (fun T X => T * X) L)
        (ys.foldl (fun T X => T * frame c a m X) M) := by
    induction ys generalizing L M with
    | nil => exact g
    | cons A ys ih =>
      have f := phase_preserves c a m invariantRatio
      have h := Taylor.phase_order c a m (t A List.mem_cons_self)
      have e := Taylor.phase_transform c a m (t A List.mem_cons_self)
      have b := u A List.mem_cons_self
      rw [←e] at b
      have next := g.append (raw_preserves f b h) f h
      rw [e] at next
      exact ih (fun X hx => t X (List.mem_cons_of_mem _ hx))
        (fun X hx => u X (List.mem_cons_of_mem _ hx)) _ _ next
  exact k xs ht hu 1 1 (Tracks.unit _ α hz)

/-- Both polynomial cutoffs can grow independently. The net of original
waves is fixed before the point of evaluation and the word are chosen. -/
theorem product_words (ht : ∀ A ∈ xs, Twice A)
    (hu : ∀ A ∈ xs, Preserves (tower invariantRatio) (frame c a m A))
    (hp : p ∈ tower invariantRatio) (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (Taylor.run id xs (polynomialWave c a m α p i.1 i.2)).val z)
      jointFilter (𝓝 (wordValue c a m α p xs z)) := by
  have u := track_word c a m α ht hu hz hp
  have v : Tendsto (fun i : ℕ × ℕ => interim c a m α p xs z i.1)
      jointFilter (𝓝 (wordValue c a m α p xs z)) :=
    (mellin_second c a m α hu hp hz).comp tendsto_fst
  have h := u.add v
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [phaseError,polynomialWave,interim,sumWave_act,sub_add_cancel]

theorem product_ADM (h : ADMword xs) (hp : p ∈ tower invariantRatio)
    (hz : ShapeTime.Regular z) :
    Tendsto (fun i : ℕ × ℕ => (Taylor.run id xs (polynomialWave c a m α p i.1 i.2)).val z)
      jointFilter (𝓝 (wordValue c a m α p xs z)) :=
  product_words c a m α h.twice (h.preserves c a m _) hp hz

theorem along_diagonal {f : ℕ × ℕ → ℂ} {x : ℂ} (h : Tendsto f jointFilter (𝓝 x)) :
    Tendsto (fun n => f (n,n)) atTop (𝓝 x) := by
  have e : Tendsto (fun n : ℕ => (n,n)) atTop jointFilter := tendsto_id.prodMk tendsto_id
  exact h.comp e

theorem graph_diagonal (h : ADMword xs) (hp : p ∈ tower invariantRatio)
    (hz : ShapeTime.Regular z) :
    Tendsto (fun n => (Taylor.run id xs (polynomialWave c a m α p n n)).val z)
      atTop (𝓝 (wordValue c a m α p xs z)) :=
  by
  have e := along_diagonal (product_ADM c a m α h hp hz)
  exact e

#print axioms raw_preserves
#print axioms track_word
#print axioms product_words
#print axioms product_ADM
#print axioms graph_diagonal
end ADM.Quantum.Response.Mellin
