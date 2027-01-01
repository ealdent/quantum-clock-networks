import SplitADMContinuum
import SplitADMBetaRate

/-! The extra term in a bracket with a field-dependent shift. -/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private def movingLie (X : Vec (Jet R)) (a : Tensor (Jet R)) : Tensor (Jet R) := fun i j =>
  ∑ k, (X k ⋆ jetD chart k (a i j) + a k j ⋆ jetD chart i (X k) + a i k ⋆ jetD chart j (X k))

private theorem moving_eq (X V : Vec R) (a H : Tensor R) :
    movingLie (fun k => (X k,V k)) (jetT a H) =
      jetT (lie chart X a) (lie chart X H + lie chart V a) := by
  funext i j
  apply Prod.ext <;>
    simp only [movingLie, jetT, jetD, jetMul, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
      Prod.snd_sum, Pi.add_apply, lie, Finset.sum_add_distrib]
  abel

private theorem moving_track {W : ℝ → Vec R} {X V : Vec R}
    (h : ∀ i, Tracks (fun t => W t i) (X i, V i)) (a H : Tensor R) :
    TracksT (fun t : ℝ => lie chart (W t) (a+t • H))
      (jetT (lie chart X a) (lie chart X H + lie chart V a)) := by
  rw [← moving_eq]
  intro i j
  have ha := TracksT.line a H
  unfold lie movingLie
  refine Tracks.sum Finset.univ
    (A := fun k (t : ℝ) => W t k * chart.d k ((a+t • H) i j) +
      (a+t • H) k j * chart.d i (W t k) + (a+t • H) i k * chart.d j (W t k)) ?_
  intro k
  exact (((h k).mul ((ha i j).d k)).add ((ha k j).mul ((h k).d i))).add
    ((ha i k).mul ((h k).d j))

theorem beta_change (x : Data) (f m : R) (H Y : Tensor R) :
    let X := beta chart (metric x) f m
    let V := betaRate (metric x) (project H) f m
    avg (pair (slope (betaShift f m) x false) H + pair (slope (betaShift f m) x true) Y) =
      avg (pair (slope (shift X) x false) H + pair (slope (shift X) x true) Y) +
        gen (shift V) x := by
  dsimp only
  have hp := TracksT.line (momentum x) (project Y)
  have hq := moving_track (W := fun t : ℝ => beta chart (metric x + t • project H) f m)
    (beta_track (metric x) (project H) f m) (metric x) (project H)
  have h := (hp.pair hq).average
  rw [jetPair_eq] at h
  have he := gen_derivative (betaShift f m) x H Y
  simp only [gen, val_betaShift, metric_line, momentum_line] at he
  rw [he.unique h, pair_add, ← add_assoc, map_add, shift_change, gen, val_shift]

theorem beta_bracket (x : Data) (f m : R) (e : E) :
    pb (betaShift f m) e x =
      pb (shift (beta chart (metric x) f m)) e x +
        gen (shift (betaRate (metric x) (project (slope e x true)) f m)) x := by
  have h := beta_change x f m (slope e x true) (-(slope e x false))
  have neg {S : Type} [CommRing S] (A B : Tensor S) : pair A (-B) = -pair A B := by
    simp [pair]
  rw [pb_eq, pb_eq]
  simpa only [neg, ← sub_eq_add_neg] using h

#print axioms beta_change
#print axioms beta_bracket

end ADM.SplitADM
