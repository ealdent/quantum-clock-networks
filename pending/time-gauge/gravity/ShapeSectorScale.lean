import ShapeTower
import ShapePower

/-! # Relative scaling of the sequences of shape powers

For a term of offset k, the moving scalar power contributes exp(-4 (j-k) t).
The relative dilation absorbs every j-dependent factor. The other indices
vanish already at the level of polynomial waves. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem shape_pre (t : ℝ) (a : L) (w : Wave) (n : ℕ) :
    pre t (mult (a * invariantRatio ^ n) w) =
      ex (-4*(n:ℝ)*t) • mult (pull t a * invariantRatio ^ n) (pre t w) := by
  have e (z : Q) : v₀ (path z t) (a * invariantRatio ^ n) =
      Real.exp (-4*(n:ℝ)*t) * v₀ z (pull t a * invariantRatio ^ n) := by
    change avg (region.read (path z t) _) = _ * avg (region.read z _)
    rw [map_mul (region.read (path z t)),map_mul (region.read z),pull_read,
      map_pow,map_pow,ratio_pow_path,mul_smul_comm,map_smul,smul_eq_mul]
  apply Subtype.ext
  funext z
  rw [pre_at,mult_apply,w_smul,mult_apply,pre_at,e,Complex.ofReal_mul,ex,mul_assoc]

theorem shape_rho (s : ℝ) (a : L) (w : Wave) (n : ℕ) :
    rho s (mult (a * invariantRatio ^ n) w) =
      mult (scalarLabel s a * invariantRatio ^ n) (rho s w) := by
  have e : scalarLabel s (a * invariantRatio ^ n) = scalarLabel s a * invariantRatio ^ n := by
    apply region.extForm
    intro z
    rw [scalarLabel_read,map_mul,map_mul,scalarLabel_read,map_pow,map_pow,
      ratio_metric (y := rescalar s z) (z := z) rfl]
  have h := LinearMap.congr_fun (rho_mult s (a * invariantRatio ^ n)) w
  rw [e] at h
  exact h

theorem shape_amp (start : ℤ) (t : ℝ) {k j : ℕ} (h : k ≤ j) :
    amp (-(baseDegree start 12 j)) t * ex (-4*((j-k:ℕ):ℝ)*t) =
      amp (-(baseDegree start 12 k)) t := by
  rw [amp,amp,character,character,ex_add,Nat.cast_sub h]
  unfold baseDegree
  push_cast
  congr 1
  ring

private theorem stable (A : End)
    (term : ∀ (k : ℕ) (f : Polynomial ℂ) (a : L) (w : Wave),
      (∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) →
      A (fun j : ℕ => f.eval (j:ℂ) • mult (a * invariantRatio^(j-k)) w) ∈
        tower invariantRatio)
    (p : E) (hp : p ∈ tower invariantRatio) : A p ∈ tower invariantRatio :=
  tower_induction hp (P := fun q => A q ∈ tower invariantRatio) term
    (by dsimp only; rw [map_zero]; exact (tower invariantRatio).zero_mem)
    (fun _ _ u v => by dsimp only; rw [map_add]; exact (tower invariantRatio).add_mem u v)
    (fun _ _ u => by dsimp only; rw [map_smul]; exact (tower invariantRatio).smul_mem _ u)

theorem shape_sweep_term (start : ℤ) (t : ℝ) (k : ℕ) (f : Polynomial ℂ) (a : L)
    (w : Wave) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) :
    sweep (baseDegree start 12) t
      (fun j : ℕ => f.eval (j:ℂ) • mult (a * invariantRatio^(j-k)) w) =
      amp (-(baseDegree start 12 k)) t •
        (fun j : ℕ => f.eval (j:ℂ) • mult (pull t a * invariantRatio^(j-k)) (pre t w)) := by
  funext j
  rw [sweep_at,Pi.smul_apply]
  by_cases hj : j < k
  · rw [hf j hj,zero_smul,map_zero,smul_zero,zero_smul,smul_zero]
  · rw [map_smul,shape_pre,smul_comm _ (f.eval (j:ℂ)),smul_smul (amp _ _),
      shape_amp start t (le_of_not_gt hj),smul_comm]

theorem shape_sweep (start : ℤ) (t : ℝ) (p : E) (hp : p ∈ tower invariantRatio) :
    sweep (baseDegree start 12) t p ∈ tower invariantRatio := by
  refine stable _ ?_ p hp
  intro k f a w hf
  rw [shape_sweep_term _ _ _ _ _ _ hf]
  exact (tower invariantRatio).smul_mem _ (tower_term _ _ _ _ _ hf)

theorem shape_spin (s : ℝ) (p : E) (hp : p ∈ tower invariantRatio) :
    spin s p ∈ tower invariantRatio := by
  refine stable _ ?_ p hp
  intro k f a w hf
  have e : spin s (fun j : ℕ => f.eval (j:ℂ) • mult (a * invariantRatio^(j-k)) w) =
      (fun j : ℕ => f.eval (j:ℂ) • mult (scalarLabel s a * invariantRatio^(j-k)) (rho s w)) := by
    funext j
    rw [spin,act_at,map_smul,shape_rho]
  rw [e]
  exact tower_term _ _ _ _ _ hf

#print axioms shape_pre
#print axioms shape_rho
#print axioms shape_sweep
#print axioms shape_spin

end ADM.Quantum.Response.Order.Family
