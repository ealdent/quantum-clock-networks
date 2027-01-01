import ShapeTowerSymbol

/-! # All mixed normal operators preserve the sequence submodule

Induction is on the fixed spectator, so derivatives of the high-power factor
occur in only one commutator. No truncation of the spectator degree is used. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem tower_comm (K : region.Kernel) (U : L) (Y : L) (k : ℕ) (f : Polynomial ℂ)
    (a : L) (w : Wave) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) :
    (fun j : ℕ => f.eval (j:ℂ) •
      br (Calculus.H region.locality (region.normal K U)) (mult (a * Y^(j-k))) w) ∈ tower Y := by
  let A := Calculus.H region.locality (region.normal K U)
  refine Oscillation.induct_wave (fun v => (fun j : ℕ => f.eval (j:ℂ) •
      br A (mult (a * Y^(j-k))) v) ∈ tower Y) ?_ ?_ ?_ ?_ w
  · have h (x : L) : br A (mult x) seed = 0 :=
      Positivity.comm_unit region.locality (region.normal K U) x
    simp only [h,smul_zero]
    exact (tower Y).zero_mem
  · intro p q hp hq
    simp only [map_add,smul_add]
    exact (tower Y).add_mem hp hq
  · intro c p hp
    simp only [map_smul,smul_comm _ c]
    exact (tower Y).smul_mem c hp
  · intro b p hp
    let d := K.act (region.momenta b)
    have h (x : L) : br A (mult x) (mult b p) =
        (-2:ℂ) • mult (region.along d x) p + mult b (br A (mult x) p) := by
      apply sub_eq_iff_eq_add.mp
      exact LinearMap.congr_fun (tower_double K U x b) p
    have hb := tower_mult b hp
    simp only [map_smul] at hb
    simp only [h]
    exact tower_scale_add (-2) (f := fun j => f.eval (j:ℂ))
      (p := fun j => mult (region.along d (a * Y^(j-k))) p)
      (q := fun j => mult b (br A (mult (a * Y^(j-k))) p))
      (tower_along Y k f a p hf d) hb

theorem tower_normal (K : region.Kernel) (U : L) {Y : L} {p : ℕ → Wave} (hp : p ∈ tower Y) :
    (fun j => Calculus.H region.locality (region.normal K U) (p j)) ∈ tower Y := by
  let A := Calculus.H region.locality (region.normal K U)
  refine tower_op A hp ?_
  intro k f a w hf
  have e (x : L) : A (mult x w) = br A (mult x) w + mult x (A w) := by
    rw [br_apply,sub_add_cancel]
  simp only [e,smul_add]
  exact (tower Y).add_mem (tower_comm K U Y k f a w hf) (tower_term Y k f a (A w) hf)

theorem tower_H (u : Interaction) (Λ : ℝ) (N : R) {Y : L} {p : ℕ → Wave}
    (hp : p ∈ tower Y) : (fun j => H u Λ N (p j)) ∈ tower Y :=
  tower_normal (kernel N) (potentialDensity u Λ N) hp

theorem tower_scalarK {Y : L} {p : ℕ → Wave} (hp : p ∈ tower Y) :
    (fun j => scalarK (p j)) ∈ tower Y :=
  tower_normal (pureBlock (half L * metric.w)) 0 hp

#print axioms tower_comm
#print axioms tower_normal
#print axioms tower_H
#print axioms tower_scalarK

end ADM.Quantum.Response.Order
