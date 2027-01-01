import SliceFluxFlatPhase

/-! # Weak form of the horizontal response, grouped by polarization -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff Real
open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_neg freq_pos freq_sq orthogonalPartner
  mean_product phase_quarter d_sine d_cosine)
open Quantum.LocalHessian (sine cosine sine_eval cosine_eval phase)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Flat

/-- Electric and magnetic rows are selected by false and true, respectively. -/
def side {α : Type} (h : Bool) (F : α × α) : α := if h then F.2 else F.1

def read (F : Data) (P : Polarization) : R →ₗ[ℝ] ℝ where
  toFun g := avg (dot (times P g) F)
  map_add' g h := by
    simp only [dot,times,field,pair,smul_add,add_mul,Finset.sum_add_distrib,map_add]
    ring
  map_smul' z g := by
    simp only [dot,times,field,pair,smul_comm _ z g,smul_mul_assoc,← Finset.smul_sum,
      ← smul_add,map_smul]
    rfl

theorem read_coeff (s : ℝ) (F : Data) (i : Index) :
    coefficient (flat s) i F = (2:ℝ)⁻¹ * read F (mode i) (osc (flat s) i) := by
  rw [coefficient,LinearMap.smul_apply,smul_eq_mul,test_apply,flux_sym,wave_eq]
  simp [flux,density,flat,read]

def row (A : Tensor ℝ) (F : Tensor R) (g : R) : ℝ :=
  ∑ i, ∑ j, A i j * avg (g * F i j)

theorem read_rows (F : Data) (P : Polarization) (g : R) :
    read F P g = row P.1 F.1 g + row P.2 F.2 g := by
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,dot,times,field,pair,row,
    smul_mul_assoc,map_add,map_sum,map_smul,smul_eq_mul]

def piece (s : ℝ) (F : Data) (b : Bool) (i j : I) (g : R) (m : Label) : ℝ :=
  let P := plane m.val.1 m.val.2
  (freq m.val.1 ^ 3 / 2) * side b P i j * read F P (screen s m g)

theorem pieces (s : ℝ) (F : Data) (b : Bool) (i j : I) (g : R) :
    HasSum (piece s F b i j g)
      (avg (g * side b (response (flat_space s) (flat s) F) i j)) := by
  let a := twist (fun k => coefficient (flat s) k F)
  have hh : Rapid a := (extracted (flat_space s) F).twist_rapid
  have h : HasSum (fun k => avg (g * ((a k * side b (mode k) i j) • osc (flat s) k)))
      (avg (g * side b (response (flat_space s) (flat s) F) i j)) := by
    cases b
    · exact series_test (flat s) (hh.bound (fun k => (mode_bound k i j).1)) g
    · exact series_test (flat s) (hh.bound (fun k => (mode_bound k i j).2)) g
  refine h.prod_fiberwise fun m => ?_
  convert hasSum_fintype (fun b' : Bool =>
    avg (g * ((a (m,b') * side b (mode (m,b')) i j) • osc (flat s) (m,b')))) using 1
  rw [Fintype.sum_bool]
  simp only [a,twist,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
    read_coeff,piece,screen,map_sub,map_smul,mul_smul_comm,smul_eq_mul,ν,mode]
  ring

theorem piece_away (s : ℝ) (F : Data) (b : Bool) (i j : I)
    (p : Lattice) (r : ℝ) (m : Label) (hd : m.val.1 ≠ p) (hn : m.val.1 ≠ -p) :
    piece s F b i j (sine p r) m = 0 := by
  rw [piece,screen_away s m p r hd hn,map_zero,mul_zero]

#print axioms read_coeff
#print axioms read_rows
#print axioms pieces
#print axioms piece_away
end Flat
end ADM.Slice.GraphFlux
