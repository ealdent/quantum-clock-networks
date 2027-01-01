import GowdyVolumeSpectralBorel

/-! # The Borel projection-valued measure

The countable-additivity statement is a HasSum in the Hilbert space
for each fixed input. The scalar law is the Stieltjes measure already
specified by the continuous resolution of the identity. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Family

variable (F : Family E) {S T : Set ℝ}

theorem event_self (hS : MeasurableSet S) : IsSelfAdjoint (F.event hS) :=
  (F.represents hS).projection.self

theorem event_idem (hS : MeasurableSet S) (x : E) : F.event hS (F.event hS x) = F.event hS x :=
  (F.represents hS).projection.idem x

theorem event_le (hS : MeasurableSet S) (x : E) : ‖F.event hS x‖ ≤ ‖x‖ :=
  (F.represents hS).projection.contraction x

theorem event_inner (hS : MeasurableSet S) (x y : E) :
    ⟪F.event hS x,y⟫_ℂ = ⟪x,F.event hS y⟫_ℂ :=
  (F.represents hS).projection.symmetric x y

theorem event_law (hS : MeasurableSet S) (x : E) :
    F.μ x S = ENNReal.ofReal (‖F.event hS x‖^2) :=
  (F.represents hS).law x

theorem event_norm_sq (hS : MeasurableSet S) (x : E) :
    ‖F.event hS x‖^2 = (F.μ x).real S :=
  (F.represents hS).mass x

theorem event_restrict (hS : MeasurableSet S) (x : E) :
    F.μ (F.event hS x) = (F.μ x).restrict S :=
  (F.represents hS).restrict x

theorem event_unique (hS : MeasurableSet S) {A : E →L[ℂ] E}
    (ha : IsSelfAdjoint A) (hi : ∀ x, A (A x) = A x)
    (hm : ∀ x, ‖A x‖^2 = (F.μ x).real S) : A = F.event hS := by
  have hp : Projection A := ⟨ha,hi⟩
  have hq := (F.represents hS).projection
  have he (x : E) : ‖A x‖^2 = ‖F.event hS x‖^2 := (hm x).trans (F.event_norm_sq hS x).symm
  ext x
  exact (hp.nested hq (fun y => (he y).le) x).1.symm.trans
    (hq.nested hp (fun y => (he y).ge) x).2

theorem event_empty : F.event MeasurableSet.empty = 0 :=
  (F.represents MeasurableSet.empty).unique F.empty

theorem event_univ : F.event MeasurableSet.univ = ContinuousLinearMap.id ℂ E :=
  (F.represents MeasurableSet.univ).unique F.full

theorem event_Iic (t : ℝ) : F.event (measurableSet_Iic (a := t)) = F.P t :=
  (F.represents measurableSet_Iic).unique (F.half t)

theorem event_Ioc {s t : ℝ} (hst : s ≤ t) :
    F.event (measurableSet_Ioc (a := s) (b := t)) = F.P t - F.P s :=
  (F.represents measurableSet_Ioc).unique (F.interval hst)

theorem event_compl (hS : MeasurableSet S) :
    F.event hS.compl = ContinuousLinearMap.id ℂ E - F.event hS :=
  (F.represents hS.compl).unique (F.represents hS).compl

theorem event_union (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T) :
    F.event (hS.union hT) = F.event hS + F.event hT :=
  (F.represents (hS.union hT)).unique ((F.represents hS).union (F.represents hT) hd)

theorem event_inter (hS : MeasurableSet S) (hT : MeasurableSet T) (x : E) :
    F.event hS (F.event hT x) = F.event (hS.inter hT) x :=
  (F.represents hS).product (F.represents hT) (F.represents (hS.inter hT)) x

theorem event_disjoint (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (x : E) : F.event hS (F.event hT x) = 0 :=
  (F.represents hS).disjoint (F.represents hT) hd x

theorem event_orthogonal (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (x y : E) : ⟪F.event hS x,F.event hT y⟫_ℂ = 0 := by
  rw [F.event_inner,F.event_disjoint hS hT hd,inner_zero_right]

theorem event_hasSum {ι : Type*} [Countable ι] (U : ι → Set ℝ)
    (hu : ∀ i, MeasurableSet (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) (x : E) :
    HasSum (fun i => F.event (hu i) x) (F.event (MeasurableSet.iUnion hu) x) := by
  obtain ⟨B,hb,ht⟩ := Represents.countable_sum (fun i => F.represents (hu i)) hd
  rw [(F.represents (MeasurableSet.iUnion hu)).unique hb]
  exact ht x

theorem event_increasing {ι : Type*} [SemilatticeSup ι] [Nonempty ι] [Countable ι]
    (U : ι → Set ℝ) (hu : ∀ i, MeasurableSet (U i)) (hm : Monotone U) (x : E) :
    Tendsto (fun i => F.event (hu i) x) atTop (𝓝 (F.event (MeasurableSet.iUnion hu) x)) := by
  obtain ⟨B,hb,ht⟩ := Represents.increasing (fun i => F.represents (hu i)) hm
    (MeasurableSet.iUnion hu)
  rw [(F.represents (MeasurableSet.iUnion hu)).unique hb]
  exact ht x

#print axioms event_self
#print axioms event_idem
#print axioms event_le
#print axioms event_inner
#print axioms event_law
#print axioms event_norm_sq
#print axioms event_restrict
#print axioms event_unique
#print axioms event_empty
#print axioms event_univ
#print axioms event_Iic
#print axioms event_Ioc
#print axioms event_compl
#print axioms event_union
#print axioms event_inter
#print axioms event_disjoint
#print axioms event_orthogonal
#print axioms event_hasSum
#print axioms event_increasing

end Family
end ADM.Gowdy.VolumeSpectral
