import SliceAccuracyProbeBase
import SliceConeClassification

/-! # Repeated geometries on the original common open patch -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open Sample.Binary (coord cross mixed_normal)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] {F : ι → Frame} {s : ι → σ} {t : σ → ι}

/-- Every representative is restricted to the full original common domain.
Merely composing with a section could introduce new admissible jets. -/
def representatives (F : ι → Frame) (t : σ → ι) (u : σ) : Frame :=
  Multi.chart F (t u)

theorem representatives_injective (hr : Function.RightInverse t s)
    (he : ∀ i j, s i = s j ↔ Label F i = Label F j) :
    Function.Injective (Label (representatives F t)) := by
  intro u v h
  have heq : Label F (t u) = Label F (t v) := by
    funext z
    exact congrFun h ⟨z.val,fun _ => z.property⟩
  have hh := (he _ _).mpr heq
  rwa [hr u,hr v] at hh

/-- The same jet, pulse and linear probe, now viewed as an original test. -/
def ungroup (s : ι → σ) (T : Test (representatives F t)) : Test F :=
  ⟨T.z, fun i => T.hz (s i) i, T.k, T.m⟩

/-- Local equality of normal fields gives the same first derivative. This
also recovers the mixed coefficient with either normal in the second slot. -/
theorem raw_ungroup (hL : ∀ i, Label F i = Label F (t (s i)))
    (T : Test (representatives F t)) (i j : ι) :
    raw (ungroup s T) (i,j) = raw T (s i,s j) := by
  have hz : T.z ∈ Multi.common F := fun a => T.hz (s a) a
  have hn (a : ι) : (F a).n =ᶠ[𝓝 T.z] (F (t (s a))).n :=
    ((Multi.common_open F).eventually_mem hz).mono fun z h => congrFun (hL a) ⟨z,h⟩
  have hc (a b : ι) : T.z.2 (cross (F a) (F b) T.z (coord T.k)) =
      T.z.2 (cross (F (t (s a))) (F (t (s b))) T.z (coord T.k)) := by
    rw [← mixed_normal (hz a), ← mixed_normal (hz (t (s a))),
      (hn a).fderiv_eq, (hn b).self_of_nhds]
  have hu := hc j j
  simp only [cross,(F j).unit _ (hz j), (F (t (s j))).unit _ (hz _), neg_neg,one_smul] at hu
  change T.m (T.z.2 (cross (F j) (F i) T.z (coord T.k))) -
    T.m (T.z.2 ((F j).up T.z (coord T.k))) =
    T.m (T.z.2 (cross (F (t (s j))) (F (t (s i))) T.z (coord T.k))) -
    T.m (T.z.2 ((F (t (s j))).up T.z (coord T.k)))
  rw [hc j i,hu]

#print axioms representatives_injective
#print axioms raw_ungroup

end ADM.Slice.Accuracy
