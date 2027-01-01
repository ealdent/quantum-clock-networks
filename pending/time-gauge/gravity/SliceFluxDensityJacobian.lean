import SliceFluxDensityInverse

/-! # Smooth spatial determinant and its first variation -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

def jacMatrix (d : Vec R) : Matrix I I R :=
  fun i j => axisR j i + chart.d j (d i)

def jac (d : Vec R) : R := (jacMatrix d).det

def traceGrad (V : Vec R) : R := ∑ i, chart.d i (V i)

theorem jacMatrix_zero : jacMatrix 0 = 1 := by
  ext i j
  simp [jacMatrix,axisR,eq_comm,Matrix.one_apply]

theorem jac_zero : jac 0 = 1 := by
  rw [jac,jacMatrix_zero,Matrix.det_one]

theorem jac_regular (D : ℝ → Vec R) (h : ∀ i, Regular (fun s => D s i)) :
    Regular (fun s => jac (D s)) := by
  have e (i j : I) : Regular (fun s => jacMatrix (D s) i j) :=
    (Regular.fixed _).add ((h i).spatial j)
  have tr (i j k : I) := ((e 0 i).mul (e 1 j)).mul (e 2 k)
  simp only [jac,Matrix.det_fin_three]
  exact (((((tr 0 1 2).sub (tr 0 2 1)).sub (tr 1 0 2)).add (tr 1 2 0)).add
    (tr 2 0 1)).sub (tr 2 1 0)

variable {D : ℝ → Vec R} {V : Vec R}

theorem MarkMotion.jac_jet (q : MarkMotion V D) :
    JetVariation (fun s => jac (D s)) (traceGrad V) := by
  have e (i j : I) : JetVariation (fun s => jacMatrix (D s) i j) (chart.d j (V i)) := by
    rw [← zero_add (chart.d j (V i))]
    exact (JetVariation.const _).add ((q.jet i).d j)
  have tr (i j k : I) := ((e 0 i).mul (e 1 j)).mul (e 2 k)
  have h := (((((tr 0 1 2).sub (tr 0 2 1)).sub (tr 1 0 2)).add (tr 1 2 0)).add
    (tr 2 0 1)).sub (tr 2 1 0)
  rw [q.start,jacMatrix_zero] at h
  simp only [jac,Matrix.det_fin_three]
  convert h using 1
  simp [traceGrad,Fin.sum_univ_three,show (2 : I) ≠ 1 by decide,
    show (2 : I) ≠ 0 by decide,show (0 : I) ≠ 2 by decide,show (1 : I) ≠ 2 by decide]

theorem MarkMotion.positive (q : MarkMotion V D) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x, 0 < eval x (jac (D s)) := by
  apply q.jac_jet.base.positive
  intro x
  rw [q.start,jac_zero,map_one]
  exact zero_lt_one

theorem undo_motion (V : Vec R) : MarkMotion (-V) (undo V) :=
  ⟨undo_zero V,undo_jet V⟩

theorem inverse_jac_jet (V : Vec R) :
    JetVariation (fun s => jac (undo V s)) (-(traceGrad V)) := by
  simpa only [traceGrad,Pi.neg_apply,map_neg,Finset.sum_neg_distrib]
    using (undo_motion V).jac_jet

#print axioms jac_regular
#print axioms MarkMotion.jac_jet
#print axioms MarkMotion.positive
#print axioms inverse_jac_jet
end ADM.Slice.GraphFlux.ProperNormal
