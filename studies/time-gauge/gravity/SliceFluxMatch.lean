import SliceFluxFire

/-! # Separating conformal phase, scale and signed change of scale from local masks -/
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

def Matches (k : Spacelike V) (x y : Space) (c d : ℝ) (T U : R) (m : Label) : Prop :=
  ∀ (u : Bool) (q : Center), ∀ᶠ n in atTop, Agrees k x y (m,u) c d
    (T,carrier m (mask q n)) (U,carrier m (mask q n))

variable {m : Label}

theorem Matches.lock (e : Matches k x y c d T U m) (h : Charted c T) (g : Charted d U)
    (hx : ‖x‖=1) (hy : ‖y‖=1) : Locked k x y T U m := by
  intro u
  simp only [carrier_read h.space k hx,carrier_read g.space k hy]
  apply mask_equal
  intro q
  filter_upwards [e u q] with n hn
  have hp := (hn.jets h g hx hy (base_small h.space k hx (m,u) q n)
    (base_small g.space k hy (m,u) q n)).1
  simpa only [carrier_read h.space k hx,carrier_read g.space k hy] using hp

theorem Matches.first (e : Matches k x y c d T T axial) (h : Charted c T) (g : Charted d T)
    (hx : ‖x‖=1) (hy : ‖y‖=1) : reciprocalScale c T = reciprocalScale d T := by
  apply ray_injective h.space
  intro u
  simp only [ray_eq h.space]
  apply mask_equal
  intro q
  filter_upwards [e u q] with n hn
  have hp := (hn.jets h g hx hy (base_small h.space k hx (axial,u) q n)
    (base_small g.space k hy (axial,u) q n)).2.1
  simp only [changeReading,velocity,add_zero] at hp
  have eq : ray T (reciprocalScale c T) u (mask q n) =
      ray T (reciprocalScale d T) u (mask q n) := hp
  simpa only [ray_eq h.space] using eq

theorem Matches.second (e : Matches k x y c d T T axial) (h : Charted c T) (g : Charted d T)
    (hx : ‖x‖=1) (hy : ‖y‖=1) : reciprocalSlope c = reciprocalSlope d := by
  have hw := e.first h g hx hy
  apply twice_identifies (k:=k) h.space hx hy h.positive
  intro u
  have eq (a : R) := twice_difference h.space k hx hy (reciprocalScale c T)
    (reciprocalSlope c) (reciprocalSlope d) u a
  suffices hz : ∀ a, ray T ((reciprocalSlope c - reciprocalSlope d) *
      b T (reciprocalScale c T) 1) u a = ray T 0 u a by
    intro a
    exact sub_eq_zero.mp ((eq a).trans ((hz a).trans (ray_zero h.space u a)))
  simp only [ray_eq h.space]
  apply mask_equal
  intro q
  filter_upwards [e u q] with n hn
  have hp := (hn.jets h g hx hy (base_small h.space k hx (axial,u) q n)
    (base_small g.space k hy (axial,u) q n)).2.2
  dsimp only at hp
  rw [← hw] at hp
  have hu := eq (mask q n)
  rw [twice,twice,hp,sub_self,← ray_zero h.space u (mask q n)] at hu
  simpa only [ray_eq h.space] using hu.symm
#print axioms Matches.lock
#print axioms Matches.first
#print axioms Matches.second

end ADM.Slice.GraphFlux.ProperNormal
