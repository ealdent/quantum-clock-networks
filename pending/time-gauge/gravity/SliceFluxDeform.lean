import SliceFluxDeformSegment

/-! # Uniqueness on all data and the actual evolution on radiative data -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


variable {N : R} {F G : ℝ → Data}

theorem ParallelOn.unique (hf : ParallelOn T N F) (hg : ParallelOn T N G)
    (h : Spacelike T) (k : Spacelike (T+N)) (hi : F 0 = G 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F t = G t := by
  have hv := hf.sub hg h k
  have hm := hv.pair hv h k t ht
  simp only [hi,sub_self,← test_apply,map_zero] at hm
  have hn (x : Point) := detect (h.segment k ht)
    (vanish (density_nonneg (h.segment k ht) (F t-G t)) hm x)
  apply Prod.ext <;> funext i j <;> apply eval_ext <;> intro x
  · simpa [sub_eq_zero] using (hn x).1 i j
  · simpa [sub_eq_zero] using (hn x).2 i j

theorem ParallelOn.silent (hf : ParallelOn T N F) (h : Spacelike T)
    (k : Spacelike (T+N)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    SilentData (T+t • N) (F t) ↔ SilentData T (F 0) := by
  simp only [SilentData,hf.read h k t ht]

theorem ParallelOn.eq_move (hf : ParallelOn T N F) (h : Spacelike T)
    (k : Spacelike (T+N)) {a : Index → ℝ} (ha : Rapid a) (hi : F 0 = build T ha)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F t = move h (T+t • N) (F 0) := by
  rw [hi,move_build]
  exact hf.unique (parallel_build h k ha) h k (by simpa only [_root_.zero_smul,add_zero] using hi) t ht

theorem radiative_transport {a : Index → ℝ} (h : Spacelike T) (k : Spacelike (T+N))
    (ha : Rapid a) :
    ∃ F : ℝ → Data, F 0 = build T ha ∧ ParallelOn T N F ∧
      ∀ G : ℝ → Data, G 0 = F 0 → ParallelOn T N G →
        ∀ t ∈ Icc (0:ℝ) 1, G t = move h (T+t • N) (F 0) := by
  have hi : build (T+(0:ℝ) • N) ha = build T ha := by rw [_root_.zero_smul,add_zero]
  refine ⟨fun t => build (T+t • N) ha,hi,parallel_build h k ha,?_⟩
  intro G hG hg t ht
  exact (hg.eq_move h k ha (hG.trans hi) t ht).trans (by rw [hG])

#print axioms ParallelOn.unique
#print axioms ParallelOn.silent
#print axioms ParallelOn.eq_move
#print axioms radiative_transport
end ADM.Slice.GraphFlux
