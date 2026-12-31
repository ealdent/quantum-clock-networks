import SliceFluxDistinguish

/-! # A common detector prescription with no unknown state in its probability -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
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
open Tidal.Fock (Space ground embed ground_norm)
variable {V U : R} {x y : Space} {c d : ℝ} {k : Spacelike V}

structure Setting where
  bandBit : Bool
  phaseBit : Bool
  atMark : Center
  width : ℕ
  first : ℕ
  second : ℕ

instance : Countable Setting :=
  Function.Injective.countable (f:=fun s : Setting =>
    (s.bandBit,s.phaseBit,s.atMark,s.width,s.first,s.second)) (by
      rintro ⟨a,b,u,l,n,m⟩ ⟨a',b',u',l',n',m'⟩
      simp)

def Setting.port (s : Setting) := (band s.bandBit,s.phaseBit)

def Setting.detector (s : Setting) (T : R) := start T s.bandBit s.atMark s.width

def Setting.target (s : Setting) (c : ℝ) (T : R) :=
  settled c (s.detector T) s.first s.second

def Setting.Works (s : Setting) (c : ℝ) (T : R) :=
  admissible c T s.first s.second ∧
  |avg (dot (s.target c T).2 (wave (s.target c T).1 s.port))| < 8

def Setting.prob (s : Setting) (c : ℝ) (T : R) :=
  (1 + Real.sin (2 * (1/16) * avg (dot (s.target c T).2 (wave (s.target c T).1 s.port))))/2

variable {s : Setting}

theorem Setting.Works.space (h : s.Works c T) : Spacelike (s.target c T).1 :=
  h.1.final

theorem Setting.Works.readout (h : s.Works c T) (k : Spacelike V) (hx : ‖x‖ = 1) :
    signal k x c T s.bandBit s.phaseBit s.atMark s.width s.first s.second = s.prob c T :=
  chance_eq h.space k hx s.port (s.target c T).2 _

theorem Setting.Works.range (h : s.Works c T) :
    s.prob c T ∈ Icc (1/16:ℝ) (15/16) := by
  let z := 2 * (1/16) * avg (dot (s.target c T).2 (wave (s.target c T).1 s.port))
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*(1/16))]
    linarith [h.2]
  have hc : 1/2 ≤ Real.cos z := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z),(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hs : Real.sin z ^ 2 ≤ 3/4 := by nlinarith [Real.sin_sq_add_cos_sq z]
  change (1+Real.sin z)/2 ∈ Icc (1/16:ℝ) (15/16)
  constructor <;> nlinarith
#print axioms Setting.Works.space
#print axioms Setting.Works.readout
#print axioms Setting.Works.range

end ADM.Slice.GraphFlux.ProperNormal
