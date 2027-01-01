import SplitNodeShiftBase
import SplitLaplaceFit

/-! # The centered difference of the shift coefficient contributes no field letters -/
noncomputable section
namespace ADM.Split.NodeShift
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick Laplace

theorem fit_coefficient_diff {κ : Type} {n : ℕ} (x : Site n) (a : I) (r : Radius)
    (f : R) : Fits x (· = []) (.step (.diff a r) (.coeff f) : Form κ) :=
  Fits.step r a (Block.on_atom _ rfl) (Block.on_atom _ rfl)

private theorem mul_coefficient_diff {κ : Type} {n : ℕ} {x : Site n}
    {J : List (Addr n κ) → Prop} {e : Form κ} (h : Fits x J e)
    (a : I) (f : R) : Fits x J (.mul e (.step (.diff a r1) (.coeff f))) :=
  h.mul (fit_coefficient_diff x a r1 f) (by rintro l _ hl rfl; simpa using hl)

theorem fit_spatial (n : ℕ) (X : Vec R) : Shift n (spatial X) := by
  intro y
  apply Fits.total
  intro i
  apply Fits.total
  intro j
  have hd : Fits y (Distant y) (Expr.total fun k =>
      Expr.add (.add (.mul (.coeff (X k)) (movedD k i j))
        (.mul (moved k j) (.step (.diff i r1) (.coeff (X k)))))
      (.mul (moved i k) (.step (.diff j r1) (.coeff (X k))))) :=
    Fits.total fun k => (((fit_movedD y k i j).coeff_left _).add
      (mul_coefficient_diff (fit_moved y k j) i _)).add
        (mul_coefficient_diff (fit_moved y i k) j _)
  refine (fit_p y i j).mul (L := ApartPair) hd ?_
  rintro _ _ ⟨a,rfl,ha,rfl⟩ ⟨b,rfl,hb,hf⟩
  exact ⟨a,b,rfl,ha,hb,hf⟩

theorem dc (X : Vec R) (f : R) : W.Safe (.fork (DS X) (CE f)) :=
  ⟨trivial, trivial, fun j =>
    Shift.dh (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (fit_spatial _ X) (W.index_ge j) (fit_edge (W.index_ge j)) f⟩

theorem dc_centered (X : Vec R) (f : R) : W.Safe (.fork (DS X) (C f)) :=
  ⟨trivial, trivial, fun j =>
    Shift.dh (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (fit_spatial _ X) (W.index_ge j) (fit_normal (W.index_ge j)) f⟩

theorem dd (X Y : Vec R) : W.Safe (.fork (DS X) (DS Y)) :=
  ⟨trivial, trivial, fun j =>
    Shift.dd (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (fit_spatial _ X) (fit_spatial _ Y)⟩

#print axioms fit_coefficient_diff
#print axioms fit_spatial
#print axioms dc
#print axioms dc_centered
#print axioms dd

end ADM.Split.NodeShift
