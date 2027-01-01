import TorusQuantumCompare
import TorusQuantumWave
import TorusQuantumSelection

/-! # Coherent displacement inclusions and momentum-preserving occupations -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {S T : Finset Site} {s t c r : ℝ} (b : ScaleTT.Frame) (ρ : Width)

variable (k : S ⊆ T)

def siteIn (k : S ⊆ T) : ↥S ↪ ↥T :=
  ⟨fun i => ⟨i.val,k i.property⟩,fun _ _ h => Subtype.ext (congrArg (fun i : ↥T => i.val) h)⟩

def modeIn (k : S ⊆ T) : Mode S ↪ Mode T :=
  (Function.Embedding.refl (Fin 5)).sumMap
    ((siteIn k).prodMap (Function.Embedding.refl Bool))

@[simp] theorem modeIn_hom (i : Fin 5) :
    modeIn k (.inl i) = .inl i := rfl

@[simp] theorem modeIn_wave (i : ↥S) (d : Bool) :
    modeIn k (.inr (i,d)) = .inr (siteIn k i,d) := rfl

theorem modeIn_trans {U : Finset Site} (l : T ⊆ U) (i : Mode S) :
    modeIn l (modeIn k i) = modeIn (k.trans l) i := by cases i <;> rfl

@[simp] theorem modeIn_refl (i : Mode S) :
    modeIn (Finset.Subset.refl S) i = i := by cases i <;> rfl

@[simp] theorem component_grow (j : I) (i : Mode S) :
    component j (modeIn k i) = component j i := by cases i <;> rfl

@[simp] theorem momentum_grow (μ : Occ S) :
    momentum (μ.map (modeIn k)) = momentum μ := by
  funext j
  simp only [momentum,Multiset.map_map,Function.comp_def,component_grow]

@[simp] theorem raise_same (z : Phase (Mode S)) (i : Fin 5) :
    (raise (modeIn k) z).2 (.inl i) = z.2 (.inl i) :=
  raise_image (modeIn k) z (.inl i)

@[simp] theorem raise_old (z : Phase (Mode S)) (i : ↥S) (d : Bool) :
    (raise (modeIn k) z).2 (.inr (siteIn k i,d)) = z.2 (.inr (i,d)) :=
  raise_image (modeIn k) z (.inr (i,d))

theorem raise_new (z : Phase (Mode S)) (i : ↥T) (hi : i.val ∉ S) (d : Bool) :
    (raise (modeIn k) z).2 (.inr (i,d)) = 0 := by
  apply raise_outside
  rintro ⟨j,hj⟩
  rcases j with j|⟨j,e⟩
  · cases hj
  · have hji : siteIn k j = i := congrArg Prod.fst (Sum.inr.inj hj)
    subst i
    exact hi j.property

theorem decode_grow (z : Phase (Mode S)) :
    decode b ρ T (raise (modeIn k) z) =
      (z.1,growCoord k (decode b ρ S z).2.1,growCoord k (decode b ρ S z).2.2) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · change shearQ _ _ _ = shearQ _ _ _
    funext i
    simp [shearQ]
  · change b.q (fun i => (raise (modeIn k) z).2 (.inr i)) =
      LatticeChart.embedCoord k (b.q (fun i => z.2 (.inr i)))
    funext i d
    by_cases hi : i.val ∈ S
    · rw [LatticeChart.embedCoord_at k _ ⟨i.val,hi⟩ d]
      change b.q _ (siteIn k ⟨i.val,hi⟩) _ = _
      simp only [ScaleTT.Frame.q,raise_old]
      rfl
    · rw [LatticeChart.embedCoord_outside k _ i hi d]
      simp [ScaleTT.Frame.q,raise_new k z i hi]
  · change shearP _ _ _ = shearP _ _ _
    funext i
    simp [shearP]
  · change b.p (fun i => (raise (modeIn k) z).2 (.inr i)) =
      LatticeChart.embedCoord k (b.p (fun i => z.2 (.inr i)))
    funext i d
    by_cases hi : i.val ∈ S
    · rw [LatticeChart.embedCoord_at k _ ⟨i.val,hi⟩ d]
      change b.p _ (siteIn k ⟨i.val,hi⟩) _ = _
      simp only [ScaleTT.Frame.p,raise_old]
      rfl
    · rw [LatticeChart.embedCoord_outside k _ i hi d]
      simp [ScaleTT.Frame.p,raise_new k z i hi]

#print axioms momentum_grow
#print axioms decode_grow

end ADM.Quantum.TorusQuantum
