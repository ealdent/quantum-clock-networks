import LapseOneReadout

/-! # Compression to the tested sector preserves the single-normal law -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

open Quantum.JetWard.Regulated (Jets jet)
open Quantum.Motion (L L_mono L_sq L_one L_smul)
variable {A : Ω → R →ₗ[ℝ] ℝ}
variable [CompleteSpace F]
/-- Only require symmetry against the first occupied row for each
smooth label. No generator of a unitary flow is assumed. -/
def Sym (s : Study R (Torus.State μ F)) (l : R) :=
  ∀ p (y : s.D), realPair (s.hit l p) y.val =
    realPair (s.F p s.ψ.val) (s.H l y)

/-- Even for a nondense domain only the component along its closure
contributes to the matrix elements. -/
def compress (s : Study R (Torus.State μ F)) : Study R (Torus.State μ F) :=
  { s with H := fun l => s.D.topologicalClosure.starProjection.toLinearMap.comp (s.H l) }

theorem compressed (x y : s.D) :
    realPair ((compress s).H l x) y.val = realPair (s.H l x) y.val := by
  change (⟪s.D.topologicalClosure.starProjection (s.H l x),y.val⟫_ℂ).re = _
  rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (s.D.le_topologicalClosure y.property)]
  rfl

theorem Form.compressible (O : Form s l p (fun z => A z p) d) (h : Readout s A) :
    Nonempty (Form (compress s) l p (fun z => A z p) d) := by
  have he (x : s.D) (n : ℕ) :
      realPair ((compress s).H l x) (O.X n).val = realPair (s.H l x) (O.X n).val := by
    change (⟪s.D.topologicalClosure.starProjection (s.H l x),(O.X n).val⟫_ℂ).re = _
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (O.X n).property]
    rfl
  exact ⟨⟨O.X,O.power,h.action p ((compress s).H l s.ψ),O.matrix,
    fun n => (O.zero n).trans (he s.ψ n).symm,
    fun n => (O.one n).trans (he ⟨s.F p s.ψ.val,s.keeps _⟩ n).symm,O.charge⟩⟩

theorem Family.compressed {P : ℕ → R} {D : ℕ → Ω → ℝ}
    (f : Family s l P (fun n z => A z (P n)) D c) (h : Readout s A) : Family (compress s) l P (fun n z => A z (P n)) D c :=
  ⟨f.var,f.charge,f.sign,fun n => (f.form n).elim fun O => O.compressible h⟩

theorem Readout.compressed (h : Readout s A) : Readout (compress s) A :=
  ⟨h.action,h.cs⟩

theorem Sym.compressed (h : Sym s l) : Sym (compress s) l := by
  intro p y
  let x : s.D := ⟨s.F p s.ψ.val,s.keeps p⟩
  change realPair ((compress s).H l x) y.val = realPair x.val ((compress s).H l y)
  rw [One.compressed, flip x.val, One.compressed, flip (s.H l y)]
  exact h p y
#print axioms compressed
#print axioms Form.compressible
#print axioms Family.compressed
#print axioms Readout.compressed
#print axioms Sym.compressed

end ADM.LapseShell.One
