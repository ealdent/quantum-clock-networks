import TorusAtlasProjectRapid

/-! # Rapid coefficients synthesize an honest smooth periodic tensor -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open TensorForm (K K_pos)
open LatticeAtlas (pol_bound component_bound)
open LatticeExact (Term)
variable {x : Data}

def piece (x : Data) (i : Index) : Tensor R := x i • atomTT i

def record (x : Data) (a b : I) (i : Index) : Term :=
  ⟨0,i.1.val,TensorForm.shift i.2.2,x i * pol i.1.val i.2.1 a b⟩

theorem record_value (x : Data) (a b : I) (i : Index) (s : ℝ) :
    (record x a b i).value s = piece x i a b := by
  simp only [record,Term.value,Int.cast_zero,zero_mul,zero_add,piece,Pi.smul_apply,atomTT,
    tensor,smul_smul]

theorem record_jet (x : Data) (a b : I) (k : ℕ) (i : Index) (y : Term.Joint) :
    ‖iteratedFDeriv ℝ k (record x a b i).sample y‖ ≤
      (2 * 3^k) * (K i ^ k * |x i|) := by
  let r := record x a b i
  have hk : r.κ ≤ 3 * K i := by
    have e : r.size ≤ ∑ _ : I, K i :=
      Finset.sum_le_sum (fun j _ => component_bound i j)
    simpa only [Term.κ,r,record,Int.cast_zero,abs_zero,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using e
  have ha : |r.c| ≤ |x i| * 2 := by
    rw [show r.c = x i * pol i.1.val i.2.1 a b from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left (pol_bound i a b) (abs_nonneg _)
  change ‖iteratedFDeriv ℝ k r.sample y‖ ≤ _
  rw [r.sample_eq,r.wavevector.iteratedFDeriv_comp_right (i:=k)
    (r.profile_smooth.of_le (show (k:WithTop ℕ∞) ≤ ∞ from mod_cast le_top (a:=(k:ℕ∞)))) y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul ((r.profile_jet k _).trans ha)
    (pow_le_pow_left₀ (norm_nonneg _) (r.wavevector_bound.trans hk) k)
      (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem record_smooth (hx : Rapid x) (a b : I) :
    ContDiff ℝ ∞ (fun y : Term.Joint => ∑' i, (record x a b i).sample y) :=
  contDiff_tsum (v:=fun k i => (2 * 3^k) * (K i ^ k * |x i|))
    (fun i => (record x a b i).sample_smooth) (fun k _ => (hx k).mul_left _)
    (fun k i y _ => record_jet x a b k i y)

def total {x : Data} (hx : Rapid x) : Tensor R := fun a b =>
  ⟨fun y => ∑' i, (record x a b i).sample (0,y),
    (record_smooth hx a b).comp (contDiff_const.prodMk contDiff_id),
    fun j y => tsum_congr fun i => periodic ((record x a b i).value 0) j y⟩

theorem eval_total (hx : Rapid x) (a b : I) (y : Point) :
    ∑' i, eval y (piece x i a b) = eval y (total hx a b) := by
  change _ = ∑' i, eval y ((record x a b i).value 0)
  simp only [record_value]

#print axioms record_smooth
#print axioms eval_total
end ADM.Quantum.TorusAtlas.Project
