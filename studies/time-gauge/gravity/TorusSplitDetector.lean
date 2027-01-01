import TorusAtlasProjectDensity

/-! # Detect smooth symmetric tensors by finite symmetric trigonometric tests -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace LatticeLift

private def componentTest (i j : I) (b : R) : Tensor R :=
  fun l k => if l = i then (if k = j then b else 0) else 0

private theorem component_pair (D : Tensor R) (i j : I) (b : R) :
    pair D (componentTest i j b) = D i j * b := by
  simp [pair,componentTest,mul_ite]

private theorem component_fourier (i j : I) {b : R} (hb : Trig b) :
    Fourier (componentTest i j b) := by
  intro l k
  unfold componentTest
  split
  · split
    · exact hb
    · exact Trig.zero
  · exact Trig.zero

theorem symmetric_trig_separates {D : Tensor R} (hs : Sym D)
    (h : ∀ A, Sym A → Fourier A → avg (pair D A) = 0) : D = 0 := by
  funext i j
  apply Project.scalar_zero
  intro b hb
  let A := componentTest i j b
  have ha : Fourier A := component_fourier i j hb
  have e := h (A + transpose A) (fun _ _ => add_comm _ _)
    (fun k l => (ha k l).add (ha l k))
  rw [pair_add,pair_transpose,sym_transpose hs,show pair D A = _ from component_pair D i j b,
    map_add] at e
  linarith

#print axioms symmetric_trig_separates
end ADM.Quantum.TorusAtlas
