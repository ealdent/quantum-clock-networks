import SplitRepeatTop

/-! # Eight trace translations select the DeWitt momentum contraction -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
variable {n : ℕ} (x : Raw n) (s : Cell n)

theorem read_p (i j : I) : read x s (p i j) = momentumAt x s i j := by
  change read x s (.coeff (half R)) * _ = _
  rw [read_half]
  rfl

theorem top_p (i j : I) : Top x s (p i j) 0 (momentumAt x s i j) := by
  unfold Top
  simp only [read_p]
  simpa [momentumAt,line,diagStep] using Lead.const (momentumAt x s i j)

theorem top_field (i j : I) :
    Top x s (.field ((i,j),false)) 1 (delta i j) :=
  Lead.line (x (s,(i,j),false)) (delta i j)

theorem top_q (i j : I) : Top x s (q i j) 1 (delta i j) := by
  have h := ((top_field x s i j).add (top_field x s j i)).halfMul
  rwa [delta_sym j i,show (1/2 : ℝ) * (delta i j + delta i j) = delta i j by ring] at h

theorem top_delta : Top x s deltaE 3 1 := by
  let z := top_q x s
  have h := (((z 0 0).mul (((z 1 1).mul (z 2 2)).sub ((z 1 2).mul (z 2 1)))).sub
    ((z 0 1).mul (((z 1 0).mul (z 2 2)).sub ((z 1 2).mul (z 2 0))))).add
    ((z 0 2).mul (((z 1 0).mul (z 2 1)).sub ((z 1 1).mul (z 2 0))))
  simpa [deltaE,delta,z] using h

theorem top_lower (i j : I) :
    Top x s (loweredE i j) 2 (momentumAt x s i j) := by
  have h := Top.total fun k => (top_q x s i k).mul (Top.total fun l =>
    (top_q x s j l).mul (top_p x s k l))
  simpa [loweredE,delta] using h

def flat (M : Tensor ℝ) :=
  (∑ i, ∑ j, M i j * M i j) - (1/2:ℝ) * ((∑ i, M i i) * (∑ i, M i i))

theorem top_trace : Top x s (pairE q p) 1 (∑ i, momentumAt x s i i) := by
  have h := Top.total fun i => Top.total fun j => (top_q x s i j).mul (top_p x s i j)
  simpa [pairE,delta] using h

theorem top_kinetic : Top x s kinetic 8 (flat (momentumAt x s)) := by
  have h := Top.total fun i => Top.total fun j => (top_p x s i j).mul (top_lower x s i j)
  have k := top_trace x s
  have r := ((top_delta x s).mul (top_delta x s)).mul (h.sub (k.mul k).halfMul)
  rw [one_mul,one_mul] at r
  exact r

#print axioms read_p
#print axioms top_p
#print axioms top_field
#print axioms top_q
#print axioms top_delta
#print axioms top_lower
#print axioms top_trace
#print axioms top_kinetic

end ADM.Split.Repeat
