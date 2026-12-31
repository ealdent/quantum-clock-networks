import SplitADMTracks

/-!
Polynomial derivative of the structure function, without any inverse.
A cofactor is homogeneous quadratic, so polarization gives its exact
first variation even at degenerate data.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def cofRate (a H : Tensor R) : Tensor R := cof (a+H) - cof a - cof H

def betaRate (a H : Tensor R) (f m : R) : Vec R :=
  (4 * det a ^ 3 * pair (cof a) H) • applyVec (cof a) (Metric.wedge chart f m) +
  (det a ^ 4) • applyVec (cofRate a H) (Metric.wedge chart f m)

private theorem minor_track (a b c d u v w y : R) :
    Tracks (fun t : ℝ => (a + t • u) * (b + t • v) - (c + t • w) * (d + t • y))
      (a*b-c*d, ((a+u)*(b+v)-(c+w)*(d+y)) - (a*b-c*d) - (u*v-w*y)) := by
  have h := ((Tracks.line a u).mul (Tracks.line b v)).sub
    ((Tracks.line c w).mul (Tracks.line d y))
  have e : (a,u) ⋆ (b,v) - (c,w) ⋆ (d,y) =
      (a*b-c*d, ((a+u)*(b+v)-(c+w)*(d+y)) - (a*b-c*d) - (u*v-w*y)) := by
    apply Prod.ext <;> simp only [jetMul, Prod.fst_sub, Prod.snd_sub]
    ring
  rwa [e] at h

theorem cof_track (a H : Tensor R) (i j : I) :
    Tracks (fun t : ℝ => cof (a + t • H) i j) (cof a i j, cofRate a H i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [cofRate, cof] <;> exact minor_track _ _ _ _ _ _ _ _

private theorem fourth_det (a H : Tensor R) :
    Tracks (fun t : ℝ => det (a + t • H) ^ 4)
      (det a ^ 4, 4 * det a ^ 3 * pair (cof a) H) := by
  have h : Tracks (fun t : ℝ => det (a + t • H)) (det a, pair (cof a) H) := by
    refine ⟨by simp, ?_⟩
    have hd := Quantum.det_jet (q := fun t : ℝ => a + t • H) (u := H)
      (fun _ _ => JetVariation.line _ _)
    simpa only [zero_smul, add_zero] using hd
  have k := (h.mul h).mul (h.mul h)
  have e (x y : R) :
      ((x,y) ⋆ (x,y)) ⋆ ((x,y) ⋆ (x,y)) = (x^4, 4*x^3*y) := by
    apply Prod.ext <;> simp only [jetMul] <;> ring
  rw [e] at k
  simpa only [show ∀ x : R, x^4 = x*x*(x*x) from fun x => by ring] using k

private theorem cof_vec_track (a H : Tensor R) (W : Vec R) (i : I) :
    Tracks (fun t : ℝ => applyVec (cof (a+t • H)) W i)
      (applyVec (cof a) W i, applyVec (cofRate a H) W i) := by
  have h := Tracks.sum Finset.univ
    (A := fun j (t : ℝ) => cof (a + t • H) i j * W j)
    (B := fun j => (cof a i j, cofRate a H i j) ⋆ (W j,0))
    (fun j => (cof_track a H i j).mul (Tracks.const _))
  have e : (∑ j, (cof a i j, cofRate a H i j) ⋆ (W j,0)) =
      (applyVec (cof a) W i, applyVec (cofRate a H) W i) := by
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, applyVec, jetMul, mul_zero, add_zero]
  rw [e] at h
  exact h

theorem beta_track (a H : Tensor R) (f m : R) (i : I) :
    Tracks (fun t : ℝ => beta chart (a + t • H) f m i)
      (beta chart a f m i, betaRate a H f m i) :=
  (fourth_det a H).mul (cof_vec_track a H (Metric.wedge chart f m) i)

#print axioms cof_track
#print axioms beta_track

end ADM.SplitADM
