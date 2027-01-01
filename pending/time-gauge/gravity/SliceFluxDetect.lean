import SliceFluxCoincide

/-! # Zero local energy forces all electric and magnetic entries to vanish -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {F : Data} {x : Point}

theorem vanish {f : R} (hf : ∀ x, 0 ≤ eval x f) (hm : avg f = 0) (x : Point) :
    eval x f = 0 := by
  by_contra hn
  exact (avg_pos_of_point f hf x ((hf x).lt_of_ne (Ne.symm hn))).ne' hm

theorem pair_detect (A : Tensor R) (ha : eval x (pair A A) = 0) (j k : I) :
    eval x (A j k) = 0 := by
  have he := entry_bound (fun j k => eval x (A j k)) j k
  simp only [pair,map_sum,map_mul] at ha he
  rw [ha] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem detect (h : Spacelike T) (he : eval x (density T F F) = 0) :
    ZeroAt F x := by
  rw [complete_square,map_add,map_add,map_mul,map_sub,map_one] at he
  have hn : 0 ≤ eval x (∑ j, (∑ i, normal T i * F.1 i j)^2) := by
    simp only [map_sum,map_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := sub_pos.mpr (h x)
  have ha := pair_pos (F.2-cross (normal T) F.1) x
  have hb := mul_nonneg hp.le (pair_pos F.1 x)
  have ez : eval x (pair F.1 F.1) = 0 :=
    (mul_eq_zero.mp (show (1-eval x (mag (normal T))) * eval x (pair F.1 F.1) = 0 by
      linarith only [he,hn,ha,hb])).resolve_left hp.ne'
  have et := pair_detect _ ez
  refine ⟨et,fun j k => ?_⟩
  have eq := pair_detect (F.2-cross (normal T) F.1) (x:=x)
    (by linarith only [he,hn,ha,hb]) j k
  have ee : eval x (cross (normal T) F.1 j k) = 0 := by
    fin_cases j <;> simp [cross,et]
  rwa [Pi.sub_apply,Pi.sub_apply,map_sub,ee,sub_zero] at eq

#print axioms vanish
#print axioms pair_detect
#print axioms detect

end ADM.Slice.GraphFlux
