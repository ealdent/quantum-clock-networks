import GowdyVolumeUVCohRead

/-! # Bounded symmetric tests across momentum fibres -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  op : ℝ → E →L[ℂ] E
  joint : Continuous (fun p : ℝ × E => op p.1 p.2)
  le : ∀ k x, ‖op k x‖ ≤ ‖x‖
  sym : ∀ k x y, ⟪op k x,y⟫_ℂ = ⟪x,op k y⟫_ℂ

namespace Test
variable (T : Test E) (v w : Kin E)

theorem mem : MemLp (fun k => T.op k (v k)) 2 volume :=
  (Lp.memLp v).mono (T.joint.comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable v)))
    (ae_of_all _ fun k => T.le k (v k))

def map (v : Kin E) : Kin E := (T.mem v).toLp _

theorem ae : ∀ᵐ k : ℝ, T.map v k = T.op k (v k) := (T.mem v).coeFn_toLp

theorem contract : ‖T.map v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [T.ae v] with k hk
  rw [hk]
  exact T.le k _

def linear : Kin E →ₗ[ℂ] Kin E where
  toFun := T.map
  map_add' x y := by
    apply Lp.ext
    filter_upwards [T.ae x,T.ae y,T.ae (x+y),Lp.coeFn_add x y,
      Lp.coeFn_add (T.map x) (T.map y)] with k hx hy ht hk hu
    rw [ht,hu,hk]
    change T.op k (x k + y k) = T.map x k + T.map y k
    rw [hx,hy,map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [T.ae x,T.ae (c • x),Lp.coeFn_smul c x,
      Lp.coeFn_smul c (T.map x)] with k hx ht hk hu
    rw [ht,hk]
    change T.op k (c • x k) = (c • T.map x) k
    rw [hu]
    change T.op k (c • x k) = c • T.map x k
    rw [hx,map_smul]

def bounded : Kin E →L[ℂ] Kin E := T.linear.mkContinuous 1
  (fun v => by rw [one_mul]; exact T.contract v)

theorem norm_le : ‖T.bounded‖ ≤ 1 :=
  T.bounded.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact T.contract x)

theorem symmetric : ⟪T.bounded v,w⟫_ℂ = ⟪v,T.bounded w⟫_ℂ := by
  change ⟪T.map v,w⟫_ℂ = ⟪v,T.map w⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.ae v,T.ae w] with k hv hw
  rw [hv,hw,T.sym]

theorem average : ⟪v,T.bounded v⟫_ℂ = ∫ k, ⟪v k,T.op k (v k)⟫_ℂ := by
  change ⟪v,T.map v⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.ae v] with k hv
  rw [hv]

end Test

#print axioms Test.mem
#print axioms Test.ae
#print axioms Test.contract
#print axioms Test.norm_le
#print axioms Test.symmetric
#print axioms Test.average

end ADM.Gowdy.VolumeUV.Coherence
