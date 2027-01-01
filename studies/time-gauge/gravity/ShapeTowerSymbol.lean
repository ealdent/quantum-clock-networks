import ShapeTowerDerivative

/-! # The insertion calculus for arbitrary local shifts and mixed normal kernels -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem tower_scale_add {Y : L} {f : ℕ → ℂ} {p q : ℕ → Wave} (c : ℂ)
    (hp : (fun j => f j • p j) ∈ tower Y)
    (hq : (fun j => f j • q j) ∈ tower Y) :
    (fun j => f j • (c • p j + q j)) ∈ tower Y := by
  simp only [smul_add,smul_comm _ c]
  exact (tower Y).add_mem ((tower Y).smul_mem c hp) hq

theorem tower_shift (d : J → L) {Y : L} {p : ℕ → Wave} (hp : p ∈ tower Y) :
    (fun j => Calculus.D (region.shift d) (p j)) ∈ tower Y := by
  refine tower_op (Calculus.D (region.shift d)) hp ?_
  intro k f a w hf
  have h (x : L) : Calculus.D (region.shift d) (mult x w) =
      -Complex.I • mult (region.along d x) w +
      mult x (Calculus.D (region.shift d) w) := by
    apply sub_eq_iff_eq_add.mp
    have e := Oscillation.shift_mult (region.shift d) x
    rw [tower_shift_along] at e
    exact LinearMap.congr_fun e w
  simp only [h]
  exact tower_scale_add (-Complex.I) (f := fun j => f.eval (j:ℂ))
    (p := fun j => mult (region.along d (a * Y^(j-k))) w)
    (q := fun j => mult (a * Y^(j-k)) (Calculus.D (region.shift d) w))
    (tower_along Y k f a w hf d) (tower_term _ _ _ _ _ hf)

theorem tower_D (X : Vec R) {Y : L} {p : ℕ → Wave} (hp : p ∈ tower Y) :
    (fun j => D X (p j)) ∈ tower Y := by
  unfold D tangent
  exact tower_shift _ hp

theorem tower_S (N M : R) {Y : L} {p : ℕ → Wave} (hp : p ∈ tower Y) :
    (fun j => S N M (p j)) ∈ tower Y := by
  unfold S deform
  exact tower_shift _ hp

private theorem first (n : region.calculus.Normal) (a : L) (p q : Poly L) (z : Q) :
    (br (Calculus.H region.locality n) (mult a) (Domain.wave v₀ p q)).val z =
      -2 * Domain.amp v₀ (Poly.gamma n.N (.atom a) p) (Poly.gamma n.N (.atom a) q) z :=
  Positivity.comm_wave region.locality n a p q z

/-- The potential cancels. The local vector field depends only on the other atom. -/
theorem tower_double (K : region.Kernel) (U a b : L) :
    br (br (Calculus.H region.locality (region.normal K U)) (mult a)) (mult b) =
      (-2:ℂ) • mult (region.along (K.act (region.momenta b)) a) := by
  rw [← tower_shift_along]
  let n := region.normal K U
  change br (br (Calculus.H region.locality n) (mult a)) (mult b) =
    (-2:ℂ) • mult (n.N a b)
  apply LinearMap.ext
  intro w
  obtain ⟨p,q,rfl⟩ := Domain.cases _ w
  apply Subtype.ext
  funext z
  rw [br_apply,mult_wave,LinearMap.smul_apply]
  change (br (Calculus.H region.locality n) (mult a) _).val z - (mult b _).val z =
    (-2:ℂ) * (mult _ _).val z
  rw [first,mult_apply,first,mult_apply]
  simp [Domain.wave, Domain.amp]
  ring

#print axioms tower_shift
#print axioms tower_D
#print axioms tower_S
#print axioms tower_double

end ADM.Quantum.Response.Order
