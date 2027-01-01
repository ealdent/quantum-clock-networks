import TorusHelixBase

/-! # Levi-Civita connection in the coordinate basis -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

def symbols (b H A B : ℝ) : Connection R :=
  let m := half R * constField b
  let n := m * constField H
  let r := m * (constField A * sn 0)
  let t := m * (constField A * cs 0 + constField B)
  let u := m * (constField A * cs 0 - constField B)
  ![![![0,0,0],![0,n*sn 0,-n*cs 0],![0,-n*cs 0,-n*sn 0]],
    ![![0,-r,t],![-r,0,0],![t,0,0]],
    ![![0,u,r],![u,0,0],![r,0,0]]]

theorem by_three {α : Sort*} {f g : I → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem sine_sq : sn 0 ^ 2 = 1 - cs 0 ^ 2 := eq_sub_of_add_eq (circle 0)

set_option maxHeartbeats 5000000 in
theorem connection (h a b H A B : ℝ) :
    levi chart (screw h a b) (screw H A B) = symbols b H A B := by
  apply by_three <;> apply by_three <;> apply by_three
  all_goals simp [levi,firstKind,Fin.sum_univ_three,screw,symbols,Derivation.leibniz,d_cs,d_sn]
  all_goals ring_nf
  all_goals rw [sine_sq]; ring

theorem symbols_trace (b H A B : ℝ) : trace (symbols b H A B) = 0 := by
  apply by_three <;> simp [trace,diag,slice,symbols,Fin.sum_univ_three]

#print axioms connection
#print axioms symbols_trace

end ADM.Quantum.TorusAtlas.Helix
