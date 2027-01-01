import SliceFluxResponse

/-! # Agreement of reconstructed fields where graphs meet -/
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
variable {U : R} {x : Point} {F G : Data}

/-- Equality of all eighteen entries at one spatial label. -/
def EqAt (F G : Data) (x : Point) : Prop :=
  (∀ j k, eval x (F.1 j k) = eval x (G.1 j k)) ∧
  (∀ j k, eval x (F.2 j k) = eval x (G.2 j k))

theorem EqAt.refl (F : Data) (x : Point) : EqAt F F x :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem EqAt.zero (h : EqAt F G x) (hz : ZeroAt F x) : ZeroAt G x :=
  ⟨fun j k => (h.1 j k).symm.trans (hz.1 j k),fun j k => (h.2 j k).symm.trans (hz.2 j k)⟩

theorem series_congr (e : eval x T = eval x U) {a : Index → ℝ} (ha : Rapid a) :
    eval x (series T ha) = eval x (series U ha) := by
  apply (series_at T ha x).unique
  refine (series_at U ha x).congr_fun fun i => ?_
  simp only [map_smul,osc,C_eval,arg,e]

theorem build_at (e : eval x T = eval x U) {a : Index → ℝ} (ha : Rapid a) :
    EqAt (build T ha) (build U ha) x :=
  ⟨fun j k => series_congr e (ha.bound (fun i => (mode_bound i j k).1)),
   fun j k => series_congr e (ha.bound (fun i => (mode_bound i j k).2))⟩

theorem wave_at (e : eval x T = eval x U) (i : Index) : EqAt (wave T i) (wave U i) x := by
  constructor <;> intro j k <;> simp only [wave_eq,times,field,map_smul,osc,C_eval,arg,e]

def Same (x : Point) (T U : R) : Prop :=
  (fun y => eval y T) =ᶠ[𝓝 x] fun y => eval y U

theorem Same.slope_eq (e : Same x T U) (i : I) :
    eval x (chart.d i T) = eval x (chart.d i U) := by
  rw [d_eval,d_eval,e.fderiv_eq]

#print axioms EqAt.refl
#print axioms EqAt.zero
#print axioms series_congr
#print axioms build_at
#print axioms wave_at
#print axioms Same.slope_eq

end ADM.Slice.GraphFlux
