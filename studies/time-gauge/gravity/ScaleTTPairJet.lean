import ScaleTTPairChannels

/-! # One and two circular derivatives at the homogeneous origin -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freqSq freq)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000

variable {S : Finset Site} {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

theorem jet_one (h : Inside s u.t ((r,0,0) : Input S)) (l : Label (Mode S)) :
    jet [l] (kernel b u) (origin r) = 0 := by
  rw [jet_cons,jet_nil,Bargmann.D,kernel_vertical b u h,kernel_vertical b u h,
    mul_zero,add_zero,zero_div]

private theorem channel_scalar (x y : ℝ) (d : Bool) :
    (((↑(2*(x+y)):ℂ) / 2) + Complex.I *
      (((if d then Complex.I else -Complex.I) * (↑(2*(x-y)):ℂ))/2)) / 2 =
      (↑(if d then y else x):ℂ) := by
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    push_cast <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem jet_two (h : Inside s u.t ((r,0,0) : Input S)) (i j : Mode S) (d : Bool) :
    jet [(i,true),(j,d)] (kernel b u) (origin r) =
      (↑(if d then oppositeAmplitude b r i j else sameAmplitude b r i j):ℂ) := by
  have hk : ContDiffAt ℝ 2 (kernel b u) (origin r) := by
    simpa using contDiffAt_infty.mp (kernel_origin_smooth b u h) 2
  rw [jet_cons,jet_cons,jet_nil,Bargmann.D,Bargmann.fderiv_D (j,d) hk,
    Bargmann.fderiv_D (j,d) hk]
  simp only [hessian_channels b u h,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    ite_true,mul_zero,mul_one,add_zero,zero_add,sub_zero,zero_sub,
    Complex.ofReal_zero,mul_neg]
  convert channel_scalar (sameAmplitude b r i j) (oppositeAmplitude b r i j) d using 1

private theorem weight_nodup (μ : Occ S) (h : μ.Nodup) : weight μ = 1 := by
  have he (a : Mode S) : (μ.count a).factorial = 1 :=
    Nat.factorial_eq_one.mpr (Multiset.nodup_iff_count_le_one.mp h a)
  simp [Bargmann.weight,he]

private theorem labels_pair (i j : Mode S) :
    (labels {i,j} 0).Perm [(i,true),(j,true)] := by
  have he : ({i,j} : Occ S).toList.Perm [i,j] := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList]
    rfl
  simpa [labels] using he.map (fun k => (k,true))

theorem matrix_one_vacuum (h : Inside s u.t ((r,0,0) : Input S)) (i : Mode S) :
    matrix b u r {i} 0 = 0 := by
  simp [matrix,Bargmann.entry,labels,-jet_cons,jet_one b u h]

theorem matrix_vacuum_one (h : Inside s u.t ((r,0,0) : Input S)) (i : Mode S) :
    matrix b u r 0 {i} = 0 := by
  simp [matrix,Bargmann.entry,labels,-jet_cons,jet_one b u h]

theorem matrix_two_vacuum (h : Inside s u.t ((r,0,0) : Input S)) (i j : Mode S) :
    matrix b u r {i,j} 0 = (oppositeAmplitude b r i j : ℂ) := by
  rw [matrix,Bargmann.entry,jet_perm (labels_pair i j) (kernel_origin_smooth b u h),
    jet_two b u h,if_pos rfl,weight_zero]
  by_cases he : i = j
  · subst j
    have hh : Bargmann.flip i ≠ i := by rcases i with ⟨a,d⟩; cases d <;> simp [Bargmann.flip]
    simp [oppositeAmplitude,hh]
  · rw [weight_nodup ({i,j} : Occ S) (by simp [he])]
    simp

theorem matrix_one_one (h : Inside s u.t ((r,0,0) : Input S)) (i j : Mode S) :
    matrix b u r {i} {j} = (sameAmplitude b r i j : ℂ) := by
  have hi := weight_nodup ({i} : Occ S) (by simp)
  have hj := weight_nodup ({j} : Occ S) (by simp)
  simp [matrix,Bargmann.entry,labels,-jet_cons,hi,hj,jet_two b u h]

theorem matrix_pair (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    matrix b u r {(i,true),(i,false)} 0 =
    Complex.ofReal (b.hbar * (Real.exp r * freqSq i.val.1.val / (4 * b.width i.val ^ 2) -
        b.width i.val ^ 2 / Real.exp r ^ 3)) := by
  rw [matrix_two_vacuum b u h,oppositeAmplitude,if_pos (show Bargmann.flip (i,true) = (i,false) from rfl)]
  rfl

#print axioms jet_two
#print axioms matrix_one_vacuum
#print axioms matrix_vacuum_one
#print axioms matrix_two_vacuum
#print axioms matrix_one_one
#print axioms matrix_pair
end ADM.Quantum.ScaleTT
