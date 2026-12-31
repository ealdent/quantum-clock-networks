import SignalInfo.Extension.Intrinsic

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [NeZero n] {p : Fin n → ℝ} {b : HilbertBasis ℕ ℂ H}

/-- Lindblad approximation for the dominated pairs used in Holevo
information. Compare with every orthonormal finite section, even when
its range is contained in no coordinate subspace. -/
theorem sectionUpper (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → State b) (i : Fin n) (d : ℕ) (v : Fin d → H) (o : Orthonormal ℂ v) :
    relative (sectionPos (R i).pos v) (sectionPos (opMixPos hp (fun j => (R j).pos)) v)
      ≤ lindblad (coordinates ∘ R) hp i := by
  have t := (cutMono hp (coordinates ∘ R) i).ge_of_tendsto
    (tendstoRelative hp sp (coordinates ∘ R) i)
  by_cases hd : d = 0
  · subst d
    apply le_trans _ (t 0)
    simp [relative,cutD,vNEntropy,Matrix.trace]
  haveI : NeZero d := ⟨hd⟩
  let r := fun j => (R j).pos
  let y := opMixPos hp r
  apply relativeLower _ _ (sectionKernel hp r v i)
    (fun m => sectionPos (r i) (projN b m ∘ v)) (fun m => sectionPos y (projN b m ∘ v))
    (fun m => sectionKernel hp r _ i) (sectionLim b v _) (sectionLim b v _)
  intro m
  refine le_trans ?_ (t m)
  rw [← cornerValue]
  exact contraction _ _ _ _ (coeffSmall b m o) (sectionCoeff b m v _)
    (sectionCoeff b m v _) (sectionKernel hp r _ i) (sectionKernel hp r _ i)

theorem sectionSup (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → State b) (i : Fin n) :
    IsLUB (sectionValues (R i).pos (opMixPos hp (fun j => (R j).pos)))
      (lindblad (coordinates ∘ R) hp i) := by
  constructor
  · rintro _ ⟨d,v,o,rfl⟩
    exact sectionUpper hp sp R i d v o
  intro L h
  apply le_of_tendsto' (tendstoRelative hp sp (coordinates ∘ R) i)
  exact fun m => h ⟨m,_,b.orthonormal.comp (fun a : Fin m => a.val) Fin.val_injective,
    cornerValue hp R i m⟩

theorem operatorDEq (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → State b) (i : Fin n) :
    operatorD hp (fun j => (R j).pos) i = lindblad (coordinates ∘ R) hp i :=
  (sectionSup hp sp R i).csSup_eq ⟨_,0,_,b.orthonormal.comp (fun a : Fin 0 => a.val)
    Fin.val_injective,rfl⟩

theorem lindbladLimit (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → State b) (i : Fin n) :
    Tendsto (fun m => cutD (coordinates ∘ R) hp m i) atTop
      (𝓝 (operatorD hp (fun j => (R j).pos) i)) := by
  rw [operatorDEq hp sp R]
  exact tendstoRelative hp sp _ _

theorem chiEq (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) :
    opChi hp (fun i => (R i).pos) = holevo (coordinates ∘ R) hp := by
  exact sum_congr rfl fun i _ => congrArg (p i * ·) (operatorDEq hp sp R i)

end SignalRead.Extension
