import SliceFluxMatch

/-! # Pairwise separation by a countable menu at one nonzero pulse strength -/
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
open Tidal.Fock (Space ground)
variable {V U : R} {x y : Space} {c d : ℝ} {a b : Rig} {i : Index} {k : Spacelike V}

def band (b : Bool) := if b then oblique else axial

def start (T : R) (b : Bool) (q : Center) (l : ℕ) : Rig :=
  (T, carrier (band b) (mask q l))

def signal (k : Spacelike V) (x : Space) (c : ℝ) (T : R)
    (b u : Bool) (q : Center) (l n m : ℕ) :=
  fire k x (band b,u) c (start T b q l) n m

theorem chart_identity (h : Charted c T) (g : Charted d U)
    (hx : ‖x‖=1) (hy : ‖y‖=1)
    (ha : Matches k x y c d T U axial) (ho : Matches k x y c d T U oblique) :
    c = d ∧ T = U := by
  obtain rfl := graph_identified h.space g.space hx hy
    (ha.lock h g hx hy) (ho.lock h g hx hy)
  exact ⟨slope_injective (ha.second h g hx hy),rfl⟩

/-- A single, fixed local recipe distinguishes every pair of candidates.
    The indices can be taken arbitrarily large in the indicated order. -/
theorem distinguish (h : Charted c T) (g : Charted d U)
    (k : Spacelike V) (hx : ‖x‖=1) (hy : ‖y‖=1) (hne : ¬ (c = d ∧ T = U)) :
    ∃ (b u : Bool) (q : Center), ∃ᶠ l in atTop, ∃ᶠ n in atTop, ∃ᶠ m in atTop,
      admissible c T n m ∧ admissible d U n m ∧
      signal k x c T b u q l n m ≠ signal k y d U b u q l n m := by
  by_contra hf
  have hb (b : Bool) : Matches k x y c d T U (band b) := by
    intro u q
    have hn := not_exists.mp (not_exists.mp (not_exists.mp hf b) u) q
    rw [not_frequently] at hn
    filter_upwards [hn] with l hl
    unfold Agrees
    rw [not_frequently] at hl
    filter_upwards [hl] with n hk
    rw [not_frequently] at hk
    filter_upwards [hk] with m hm
    intro hp hq
    exact Classical.byContradiction fun he => hm ⟨hp,hq,he⟩
  exact hne (chart_identity h g hx hy (hb false) (hb true))
#print axioms chart_identity
#print axioms distinguish

end ADM.Slice.GraphFlux.ProperNormal
