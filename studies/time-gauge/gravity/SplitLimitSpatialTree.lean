import SplitLimitCovariance

/-!
The exact finite Poisson bracket commutes with reindexing sites. Continuum
covariance for every tree follows by uniqueness of the grid limit.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

namespace Spatial

variable (ρ : Spatial) {κ : Type} {n : ℕ} [DecidableEq κ]

theorem coord_cov {F G : Config n κ → ℝ} (h : ∀ y, G (ρ.config y) = F y)
    (x : Config n κ) (s : Site n) (j : κ × Bool) :
    coord G (s,j) (ρ.config x) = coord F (ρ.read s,j) x := by
  have eq (u v : Site n) : ρ.read u = ρ.read v ↔ u = v := (ρ.sites n).injective.eq_iff
  have hc (t : ℝ) :
      (fun b => ρ.config x b + t * (if b = (s,j) then 1 else 0)) =
        ρ.config (fun b => x b + t * (if b = (ρ.read s,j) then 1 else 0)) := by
    funext b
    obtain ⟨u,k⟩ := b
    simp [config, eq]
  simp only [coord, hc, h]

variable [Fintype κ]

theorem poisson_cov {F G P Q : Config n κ → ℝ}
    (hp : ∀ y, P (ρ.config y) = F y) (hq : ∀ y, Q (ρ.config y) = G y) (x : Config n κ) :
    poisson P Q (ρ.config x) = poisson F G x := by
  simp only [poisson, ρ.coord_cov hp, ρ.coord_cov hq]
  congr 1
  exact Equiv.sum_comp (ρ.sites n) (fun s => ∑ a : κ,
    (coord F (s,a,false) x * coord G (s,a,true) x -
      coord F (s,a,true) x * coord G (s,a,false) x))

theorem grid_cov (t : Tree κ) (x : Config n κ) :
    (ρ.tree t).grid n (ρ.config x) = t.grid n x := by
  induction t generalizing x with
  | leaf e => exact ρ.expr_cov e x
  | fork l r hl hr => exact ρ.poisson_cov hl hr x

theorem continuum_cov (t : Tree κ) (x : κ × Bool → R) :
    (ρ.tree t).continuum (fun j => ρ.pull (x j)) = t.continuum x := by
  apply tendsto_nhds_unique _ (t.limit x)
  simpa only [← config_restrict, grid_cov] using (ρ.tree t).limit (fun j => ρ.pull (x j))

#print axioms coord_cov
#print axioms poisson_cov
#print axioms grid_cov
#print axioms continuum_cov

end Spatial

end ADM.SplitLimit
