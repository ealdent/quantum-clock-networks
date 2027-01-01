import TorusCanonicalFixed

/-! # Exact spectator decomposition of the finite carrier compression -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
open Letters (Rest rest inside_add)
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {A : Finset Site} {μ : ι → AllOcc}

/-- Fix the spectator occupation and recover the vector of active amplitudes. -/
def slice (μ : ι → AllOcc) (e : ι → V) (r : Rest A) (x : ↥neutral) : V :=
  ∑ i, x.val (μ i + r.val) • e i

private def combine (A : Finset Site) (μ : ι → AllOcc) (p : Rest A × ι) : AllOcc :=
  μ p.2 + p.1.val

omit [Fintype ι] in
private theorem combine_injective (ha : ∀ i, Inside A (μ i)) (hi : Function.Injective μ) :
    Function.Injective (combine A μ) := by
  rintro ⟨r,i⟩ ⟨r',j⟩ h
  change μ i + r.val = μ j + r'.val at h
  have hh := congrArg (insideOcc A) h
  rw [inside_add (ha i),inside_add (ha j)] at hh
  have he := hi hh
  subst j
  exact Prod.ext (Subtype.ext (add_left_cancel h)) rfl

theorem slice_sum (ha : ∀ i, Inside A (μ i)) (hm : ∀ i, momentum (μ i) = 0)
    (hi : Function.Injective μ) (e : ι → V) (B : V →L[ℂ] V) (x y : ↥neutral) :
    HasSum (fun r : Rest A => ⟪slice μ e r x,B (slice μ e r y)⟫_ℂ)
      ⟪x,(Encoding.encode ha hm e B).val y⟫_ℂ := by
  let z := (Encoding.encode ha hm e B).val y
  have hz (κ : AllOcc) (hκ : κ ∉ range (combine A μ)) : ⟪x.val κ,z.val κ⟫_ℂ = 0 := by
    have h : insideOcc A κ ∉ range μ := by
      rintro ⟨i,h⟩
      exact hκ ⟨(rest A κ,i),by
        change μ i + outsideOcc A κ = κ
        rw [h,occ_decompose]⟩
    rw [show z.val κ = 0 from Encoding.encode_outside ha hm e B y κ h,inner_zero_right]
  have hs := ((combine_injective ha hi).hasSum_iff
    (f := fun κ => ⟪x.val κ,z.val κ⟫_ℂ) hz).mpr (lp.hasSum_inner (𝕜:=ℂ) x.val z.val)
  refine (hs.prod_fiberwise (fun _ => hasSum_fintype _)).congr_fun fun r => ?_
  simp only [Function.comp_apply,combine,z,slice,Encoding.encode_row ha hm hi,
    sum_inner,inner_smul_left,map_sum,map_smul,inner_sum,inner_smul_right,RCLike.inner_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Matrix positivity tested on arbitrary vectors at each of finitely many indices. -/
def BlockPos {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (B : ι → ι → V →L[ℂ] V) : Prop :=
  ∀ x : ι → V, 0 ≤ ∑ i, ∑ j, (⟪x i,B i j (x j)⟫_ℂ).re

theorem encode_block {κ : Type*} [Fintype κ]
    (ha : ∀ i, Inside A (μ i)) (hm : ∀ i, momentum (μ i) = 0)
    (hi : Function.Injective μ) (e : ι → V) {B : κ → κ → V →L[ℂ] V}
    (hb : BlockPos B) : BlockPos (fun i j => (Encoding.encode ha hm e (B i j)).val) := by
  intro x
  have ht : HasSum (fun r : Rest A => ∑ i, ∑ j,
      (⟪slice μ e r (x i),B i j (slice μ e r (x j))⟫_ℂ).re)
      (∑ i, ∑ j, (⟪x i,(Encoding.encode ha hm e (B i j)).val (x j)⟫_ℂ).re) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ =>
      Complex.reCLM.hasSum (slice_sum ha hm hi e (B i j) (x i) (x j))
  exact hasSum_le (fun r => hb (fun i => slice μ e r (x i))) hasSum_zero ht

theorem encode_positive (ha : ∀ i, Inside A (μ i)) (hm : ∀ i, momentum (μ i) = 0)
    (hi : Function.Injective μ) (e : ι → V) {B : V →L[ℂ] V}
    (hb : ∀ x, 0 ≤ (⟪x,B x⟫_ℂ).re) : Positive (Encoding.encode ha hm e B).val := by
  intro x
  exact hasSum_le (fun r => hb (slice μ e r x)) hasSum_zero
    (Complex.reCLM.hasSum (slice_sum ha hm hi e B x x))

#print axioms slice_sum
#print axioms encode_block
#print axioms encode_positive
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
