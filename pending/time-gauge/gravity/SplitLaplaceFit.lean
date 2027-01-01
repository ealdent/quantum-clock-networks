import SplitLaplaceBase

/-! # Stencil support and exact regulated brackets for nearest-neighbor second differences -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Dispersion
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- Each literal one-sided difference retains both its shifted and its central sample. -/
theorem fit_step {κ : Type} {x : Site n} {J : List (Addr n κ) → Prop} {p : Form κ}
    (a : I) (b s : Bool)
    (h : Fits (x + rot n (edgeStep n a b)) J p) (g : Fits x J p) :
    Fits x J (.step (.edge a b s) p) :=
  Block.On.scale _ (Block.On.plus h (Block.On.scale _ g))

theorem fit_second (x : Site n) (a b i j : I) :
    Fits x (Potential x) (secondEdge a b i j) := by
  by_cases h : a = b
  · subst b
    rw [edge_same]
    apply fit_sym
    intro s
    have ha : Close x (x + rot n (arm a r1 n)) :=
      ring_close (by exact Nat.le_succ 1) (arm_ring r1 a x).1
    have hb : Close x (x + rot n (-arm a r1 n)) :=
      ring_close (by exact Nat.le_succ 1) (arm_ring r1 a x).2
    exact fit_step a false false
      (fit_step a true false
        (Fits.field (Zone.unit rfl (next_close x (arms_short n a).1 (arms_short n a).2)))
        (Fits.field (Zone.unit rfl ha)))
      (fit_step a true false (Fits.field (Zone.unit rfl hb))
        (Fits.field (Zone.unit rfl (close_self x))))
  rw [edge_mixed h]
  exact fit_ddq x a b i j

/-- Every replacement of the second derivative satisfying the same support
condition is compatible with the two original first-derivative radii. -/
theorem fit_with (hn : 20 ≤ n) (L : Second)
    (h : ∀ x : Site n, ∀ a b i j, Fits x (Potential x) (L a b i j)) :
    Normal n kinetic (potentialWith L) := by
  refine ⟨fit_kinetic, fun x => ?_⟩
  have first (a l i j : I) : Fits x (Potential x) (firstWith L a l i j) :=
    (((h x a i l j).add (h x a j l i)).sub (h x a l i j)).coeff_left _
  have gamma (a k i j : I) : Fits x (Potential x) (gammaWith L a k i j) :=
    Fits.total fun l => (fit_cof x k l).left
      (((fit_delta x).left (first a l i j) (close_self x)).sub
        (Fits.total fun u => (fit_dq x r1 a l u).layers (fit_gamma x r2 u i j) hn))
      (close_self x)
  have tr (k : I) : Fits x (Layer 1 x) (Expr.total fun l => gammaE r1 l k l) :=
    Fits.total fun l => fit_gamma x r1 l k l
  have ric (i j : I) : Fits x (Potential x) (ricciWith L i j) :=
    Fits.total fun k =>
      (((gamma k k i j).add ((tr k).layers (fit_gamma x r2 k i j) hn)).sub
        (Fits.total fun l => (fit_gamma x r1 k i l).layers
          (fit_gamma x r2 l k j) hn)).sub (gamma i k j k)
  exact (Fits.zero _ _).sub (Fits.total fun i => Fits.total fun j =>
    (fit_cof x i j).left (ric i j) (close_self x))

theorem fit_edge (hn : 20 ≤ n) : Normal n kinetic (Dispersion.potentialWith secondEdge) :=
  fit_with hn secondEdge fit_second

theorem cc (f g : R) : W.Safe (.fork (CE f) (CE g)) :=
  ⟨trivial, trivial, fun j =>
    Normal.hh (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (fit_edge (W.index_ge j)) f g⟩

theorem dc (X : Vec R) (f : R) : W.Safe (.fork (D X) (CE f)) :=
  ⟨trivial, trivial, fun j =>
    Shift.dh (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (fit_shift _ X) (W.index_ge j) (fit_edge (W.index_ge j)) f⟩

#print axioms fit_step
#print axioms fit_second
#print axioms fit_with
#print axioms fit_edge
#print axioms cc
#print axioms dc

end ADM.Split.Laplace
