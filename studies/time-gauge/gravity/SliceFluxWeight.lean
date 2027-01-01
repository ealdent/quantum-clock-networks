import SliceFluxPencil

/-! # The graph measure is the normal matrix pairing -/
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
theorem pair_cross (v : Vec R) (A B : Tensor R) :
    pair (cross v A) B = ∑ i, v i * pair (rotate i A) B := by
  let L : Tensor R →ₗ[R] R :=
    { toFun := fun C => pair B C
      map_add' := pair_add B
      map_smul' := fun z C => pair_mul B C z }
  rw [cross_basis,pair_comm]
  change L (∑ i, v i • rotate i A) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,pair_comm]; rfl

theorem dot_sub (F G H : Data) :
    dot (F-G) H = dot F H - dot G H := by
  have hs (A B D : Tensor R) : pair (A-B) D = pair A D - pair B D := by
    rw [pair_comm,pair_sub,pair_comm D A,pair_comm D B]
  simp only [dot,Prod.fst_sub,Prod.snd_sub,hs]
  abel

theorem dot_scale (r : R) (F G : Data) : dot (r • F) G = r * dot F G := by
  have hs (A B : Tensor R) : pair (r • A) B = r * pair A B := by
    rw [pair_comm,pair_mul,pair_comm B A]
  simp only [dot,Prod.smul_fst,Prod.smul_snd,hs,mul_add]

theorem pencil_current (v : Vec R) (F G : Data) :
    dot (pencil v F) G = ∑ i, v i * crossing i F G := by
  have he : pair (-cross v F.2) G.1 = pair (cross v G.1) F.2 := by
    rw [pair_comm,← zero_sub,pair_sub,pair_zero,zero_sub,← cross_skew]
  rw [dot,pencil_apply]
  simp only [he,pair_cross,crossing,mul_add,Finset.sum_add_distrib]
  rw [add_comm]

theorem density_gate (T : R) (F G : Data) :
    density T F G = dot (gate T F) G := by
  rw [gate_apply,dot_sub,pencil_current]; rfl

#print axioms pair_cross
#print axioms dot_sub
#print axioms dot_scale
#print axioms pencil_current
#print axioms density_gate

end ADM.Slice.GraphFlux
