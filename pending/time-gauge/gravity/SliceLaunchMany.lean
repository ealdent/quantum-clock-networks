import SliceLaunchBlind

/-! # Arbitrarily many vacuum histories inside any initial momentum window -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Pair Sample Multi
open Sample.Binary (coord site ratio cross response)
open LaunchJensen (average reciprocal)
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {r : ι → ℝ}
  {h m : ℝ} {z : Jet} {k : Fin 3} {l : V →L[ℝ] ℝ}
open Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Quantum.TorusAtlas.Clip (Window)
variable {s c a t : ℝ} {u : Atlas s c}
open Quantum.TorusAtlas.Homogeneous (datum datum_pure datum_zero datum_eq local_trajectory positive_kick)
variable {δ : ℝ}

/-- No separation lower bound or bound on the number of candidates is needed. -/
theorem many (w : Window u a) (j : Fin 5) (n : ℕ) (hδ : 0 < δ) :
    ∃ q : Fin n → Entry u a, Function.Injective (fun i => |(q i).p|) ∧
      ∀ i, (q i).j = j ∧ |(q i).p| < δ := by
  induction n generalizing δ with
  | zero =>
    exact ⟨Fin.elim0,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,T,ε,γ,hp,hq⟩ := Motion.launch w j hδ
    obtain ⟨q,hinj,hsmall⟩ := ih (abs_pos.mpr hq.nonzero)
    let Q : Fin (n+1) → Entry u a := Fin.cons ⟨j,p,T,ε,γ,hq⟩ q
    have e : (fun i => |(Q i).p|) = Fin.cons |p| (fun i => |(q i).p|) := by
      funext i
      cases i using Fin.cases <;> simp [Q]
    refine ⟨Q,?_,?_⟩
    · rw [e,Fin.cons_injective_iff]
      exact ⟨fun ⟨i,hi⟩ => (hsmall i).2.ne hi,hinj⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨rfl,hp⟩
      | succ i =>
        simpa only [Q,Fin.cons_succ] using And.intro (hsmall i).1 ((hsmall i).2.trans hp)
#print axioms many

end Ensemble

end ADM.Slice
