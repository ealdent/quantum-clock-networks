import GowdyVolumeDetectLawHalf

/-! # Finite combinations of position readings

A uniform grid gives a sum of half-line differences. Each piece is
multiplied by the phase at its left endpoint. The finite set of
thresholds is independent of the Hilbert space. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetectLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run mass mass_antitone run_zero run_cancel)
open ArealFourier (fourier)
open ArealWindow (event_ae event_inner event_le event_idem)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

def node (l h : ℝ) (n : ℕ) : ℝ := l + n * h

theorem node_zero (l h : ℝ) : node l h 0 = l := by simp [node]

theorem node_succ (l h : ℝ) (n : ℕ) : node l h (n+1) = node l h n + h := by
  rw [node,node,Nat.cast_add,Nat.cast_one]
  ring

def thresholds (l h : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (n+1)).image (node l h)

theorem mem_thresholds (l h : ℝ) {i n : ℕ} (hi : i ≤ n) :
    node l h i ∈ thresholds l h n :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x : Kin E} {a b t p R M d : ℝ}

def stair (p l h : ℝ) : ℕ → Kin E → Kin E
  | 0, _ => 0
  | n+1, x => stair p l h n x +
      phase (-p * node l h n) • (half (node l h (n+1)) x - half (node l h n) x)

private theorem stair_gap_aux (p t l h : ℝ) (x : Kin E) (hd : 0 ≤ d)
    (n : ℕ) (hm : ∀ i, i ≤ n → |mass (node l h i) (run t x) - mass (node l h i) x| ≤ d^2) :
    ‖stair p l h n (run t x) - run t (stair p l h n x)‖ ≤ 2 * n * d := by
  induction n with
  | zero => simp [stair]
  | succ n ih =>
    have hh (i : ℕ) (hi : i ≤ n+1) :
        ‖half (node l h i) (run t x) - run t (half (node l h i) x)‖ ≤ d := by
      apply le_of_sq_le_sq _ hd
      rw [half_gap]
      exact hm i hi
    let D (i : ℕ) := half (node l h i) (run t x) - run t (half (node l h i) x)
    have he : stair p l h (n+1) (run t x) - run t (stair p l h (n+1) x) =
        (stair p l h n (run t x) - run t (stair p l h n x)) +
          phase (-p * node l h n) • (D (n+1) - D n) := by
      simp only [stair,map_add,map_smul,map_sub,D,smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Weyl.phase_norm,one_mul]
    have he' : ‖D (n+1) - D n‖ ≤ d+d :=
      (norm_sub_le _ _).trans (add_le_add (hh _ le_rfl) (hh _ (Nat.le_succ _)))
    refine (add_le_add (ih (fun i hi => hm i (Nat.le_succ_of_le hi))) he').trans_eq ?_
    rw [Nat.cast_add,Nat.cast_one]
    ring

theorem stair_gap (p t l h : ℝ) (x : Kin E) (hd : 0 ≤ d)
    (n : ℕ) (hm : ∀ c ∈ thresholds l h n, |mass c (run t x) - mass c x| ≤ d^2) :
    ‖stair p l h n (run t x) - run t (stair p l h n x)‖ ≤ 2 * n * d :=
  stair_gap_aux p t l h x hd n fun _ hi => hm _ (mem_thresholds l h hi)

#print axioms node
#print axioms node_zero
#print axioms node_succ
#print axioms thresholds
#print axioms mem_thresholds
#print axioms stair
#print axioms stair_gap

end ADM.Gowdy.VolumeDetectLaw
