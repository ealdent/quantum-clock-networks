import SplitADMContinuum

/-!
Limits of the three concrete lattice Poisson brackets and comparison with
an independently discretized field-dependent shift inside a larger tree.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem CC_limit (f m : R) (x : Data) :
    Tendsto (fun n => poisson ((normal f).grid n) ((normal m).grid n) (restrict n x))
      atTop (𝓝 (avg (pair (momentum x) (lie chart (beta chart (metric x) f m) (metric x))))) := by
  rw [← normal_normal]
  exact (Tree.fork (C f) (C m)).limit x

theorem DC_limit (X : Vec R) (f : R) (x : Data) :
    Tendsto (fun n => poisson ((shift X).grid n) ((normal f).grid n) (restrict n x))
      atTop (𝓝 (avg (lapseRate X f * density chart (metric x) (momentum x)))) := by
  rw [← shift_normal]
  exact (Tree.fork (D X) (C f)).limit x

theorem DD_limit (X Y : Vec R) (x : Data) :
    Tendsto (fun n => poisson ((shift X).grid n) ((shift Y).grid n) (restrict n x))
      atTop (𝓝 (avg (pair (momentum x) (lie chart (chart.br X Y) (metric x))))) := by
  rw [← val_shift]
  change Tendsto _ atTop (𝓝 (gen (shift (chart.br X Y)) x))
  rw [← shift_shift]
  exact (Tree.fork (D X) (D Y)).limit x

/-- Vacuum ADM in the original smooth torus conventions, now with the
weight minus five smearing. Both lattices and right sides are explicit. -/
theorem adm_limit (a P : Tensor R) (ha : Sym a) (hp : Torus.PositiveDet a) (hP : Sym P)
    (f m : R) (X Y : Vec R) :
    let G := Torus.geometry a ha hp
    let z := vac P hP
    let u := fun n => restrict n (bundle a P)
    Tendsto (fun n => poisson ((normal f).grid n) ((normal m).grid n) (u n))
      atTop (𝓝 (G.D z Torus.cell (G.metricShift (weighted G f) (weighted G m)))) ∧
    Tendsto (fun n => poisson ((shift X).grid n) ((normal f).grid n) (u n))
      atTop (𝓝 (G.H z (minimal 0) Torus.cell (weighted G (lapseRate X f)))) ∧
    Tendsto (fun n => poisson ((shift X).grid n) ((shift Y).grid n) (u n))
      atTop (𝓝 (G.D z Torus.cell (chart.br X Y))) := by
  let G := Torus.geometry a ha hp
  have hv : G.v * G.v = det G.q := Torus.volume_sq a hp
  have eq : G.q = a := rfl
  have h1 := CC_limit f m (bundle a P)
  have h2 := DC_limit X f (bundle a P)
  have h3 := DD_limit X Y (bundle a P)
  rw [metric_bundle ha, momentum_bundle _ hP] at h1 h2 h3
  have hg : density chart a P = G.v ^ 5 * G.energy (vac P hP) (minimal 0) :=
    density_metric G hv P hP
  rw [hg, ← mul_assoc] at h2
  have hb := beta_metric G hv f m
  rw [eq] at hb
  rw [← hb] at h1
  have hd (V : Vec R) :
      G.D (vac P hP) Torus.cell V = avg (pair P (lie chart V a)) := by
    change avg (pair P (lie chart V a) + 0 * _) = _
    rw [zero_mul, add_zero]
  dsimp only
  rw [hd, hd]
  exact ⟨h1,h2,h3⟩

/-- The first two brackets may be replaced by the independent polynomial
shift before taking another classical bracket. The whole shift is varied. -/
theorem CC_inside (f m : R) (u : SplitLimit.Tree Slot) :
    (Tree.fork (.fork (C f) (C m)) u).continuum =
      (Tree.fork (B f m) u).continuum := Tree.fork_congr (CC f m) rfl

theorem CC_inside_limit (f m : R) (u : SplitLimit.Tree Slot) (x : Data) :
    Tendsto (fun n => poisson (poisson ((normal f).grid n) ((normal m).grid n)) (u.grid n)
      (restrict n x) - poisson ((betaShift f m).grid n) (u.grid n) (restrict n x))
      atTop (𝓝 0) :=
  Tree.grid_gap (CC_inside f m u) x

#print axioms CC_limit
#print axioms DC_limit
#print axioms DD_limit
#print axioms adm_limit
#print axioms CC_inside
#print axioms CC_inside_limit

end ADM.SplitADM
