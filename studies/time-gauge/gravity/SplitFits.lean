import SplitLocal

/-! # Support certificates for the smooth density language -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

open TorusSpace
def Fits (x : Site n) (R : List (Addr n κ) → Prop) (e : Form κ) := (expand n e x).On R

namespace Fits
variable {x : Site n} {J K L : List (Addr n κ) → Prop} {p q : Form κ}

theorem add (h : Fits x J p) (g : Fits x J q) : Fits x J (.add p q) :=
  Block.On.plus h g

theorem sub (h : Fits x J p) (g : Fits x J q) : Fits x J (.sub p q) :=
  Block.On.plus h (Block.On.scale _ g)

theorem mul (h : Fits x J p) (g : Fits x K q)
    (t : ∀ l m, J l → K m → L (l++m)) : Fits x L (.mul p q) :=
  Block.On.prod h g t

theorem mono (h : Fits x J p) (t : ∀ l, J l → K l) : Fits x K p :=
  Block.On.mono h t

theorem coeff_left (z : R) (h : Fits x J p) : Fits x J (.mul (.coeff z) p) := by
  have h₀ : Fits x (· = []) (.coeff z : Form κ) := Block.on_atom _ rfl
  exact h₀.mul h (by rintro _ m rfl hm; exact hm)

theorem coeff_right (z : R) (h : Fits x J p) : Fits x J (.mul p (.coeff z)) := by
  have h₀ : Fits x (· = []) (.coeff z : Form κ) := Block.on_atom _ rfl
  exact h.mul h₀ (by rintro l _ hl rfl; simpa using hl)

theorem zero (x : Site n) (J : List (Addr n κ) → Prop) : Fits x J (.coeff 0) := by
  unfold Fits
  rw [expand,show sample n 0 x = 0 from map_zero (eval _)]
  exact Block.on_zero _ _

theorem total [Fintype α] {f : α → Form κ} (h : ∀ i, Fits x J (f i)) :
    Fits x J (.total f) := by
  unfold Expr.total
  induction (univ : Finset α).toList with
  | nil => exact zero x J
  | cons i l ih => exact (h i).add ih

theorem step (r : Radius) (i : Axis)
    (h : Fits (x + rot n (arm i r n)) J p) (g : Fits (x + rot n (-arm i r n)) J p) :
    Fits x J (.step (.diff i r) p) :=
  Block.On.scale _ (Block.On.plus h (Block.On.scale _ g))

theorem move (u : Near) (h : Fits (x + rot n (u.steps n)) J p) :
    Fits x J (.step (.move u) p) := h

theorem field {j : κ × Bool} (h : J [(x,j)]) : Fits x J (.field j) := Block.on_atom _ h

theorem stay (h : Fits x (central x) p) (g : Fits x (central x) q) :
    Fits x (central x) (.mul p q) := h.mul g fun _ _ a b => a.join b

theorem left {r : Site n → Prop} (h : Fits x (Frozen x) p) (g : Fits x (Zone x r) q)
    (hr : r x) : Fits x (Zone x r) (.mul p q) :=
  h.mul g fun _ _ a b => Zone.base_left a b hr

theorem freeze (h : Fits x (Frozen x) p) (g : Fits x (Frozen x) q) :
    Fits x (Frozen x) (.mul p q) := h.left g rfl

theorem center (h : Fits x (Frozen x) p) : Fits x (central x) p :=
  h.mono fun _ a => a.region

theorem layers (h : Fits x (Layer 1 x) p) (g : Fits x (Layer 2 x) q)
    (hn : 20 ≤ n) : Fits x (Potential x) (.mul p q) :=
  h.mul g fun _ _ a b => Zone.layers hn a b

end Fits

#print axioms Fits.add
#print axioms Fits.sub
#print axioms Fits.mul
#print axioms Fits.mono
#print axioms Fits.coeff_left
#print axioms Fits.coeff_right
#print axioms Fits.zero
#print axioms Fits.total
#print axioms Fits.step
#print axioms Fits.move
#print axioms Fits.field
#print axioms Fits.stay
#print axioms Fits.left
#print axioms Fits.freeze
#print axioms Fits.center
#print axioms Fits.layers

end ADM.Split
