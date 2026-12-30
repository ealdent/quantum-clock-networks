import ShapeTowerLinear

/-! # Differentiating the moving atom

The equality from the Euler variation and the local product rule are separate.
In particular, derivatives of the inserted density are retained before integration. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem tower_shift_along (d : J → L) (a : L) :
    mult ((region.shift d).S a) = mult (region.along d a) := by
  apply mult_by_value
  intro z
  rw [(region.shift d).value]
  change pairing (region.mom z a) (region.atPoint z d) =
    avg (region.read z (region.along d a))
  rw [Region.read_along,region.euler]

theorem tower_along_mul (d : J → L) (a b : L) :
    region.along d (a*b) = region.along d a * b + a * region.along d b := by
  apply region.extForm
  intro z
  simp only [Region.read_along,Region.velocity_mul,map_add,map_mul]

theorem tower_along_pow (d : J → L) (Y : L) (n : ℕ) :
    region.along d (Y^n) = (n:L) * region.along d Y * Y^(n-1) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul]
    apply region.extForm
    intro z
    rw [Region.read_along,map_zero]
    simpa only [map_one] using region.velocity_const z (region.atPoint z d) 1
  | succ n ih =>
    rw [pow_succ,tower_along_mul,ih,Nat.succ_sub_one,Nat.cast_succ]
    cases n with
    | zero => rw [pow_zero,Nat.cast_zero]; ring
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

theorem tower_power_mult (d : J → L) (a Y : L) (n : ℕ) :
    mult (region.along d (a * Y^n)) =
      mult (region.along d a * Y^n) + (n:ℂ) • mult (a * region.along d Y * Y^(n-1)) := by
  have e (x : L) : mult ((n:L)*x) = (n:ℂ) • mult x := by
    rw [Nat.cast_smul_eq_nsmul,← nsmul_eq_mul]
    exact map_nsmul multLinear n x
  rw [tower_along_mul,tower_along_pow,mult_add,← e]
  congr 2
  ring

theorem tower_along (Y : L) (k : ℕ) (f : Polynomial ℂ) (a : L) (w : Wave)
    (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) (d : J → L) :
    (fun j : ℕ => f.eval (j:ℂ) • mult (region.along d (a * Y^(j-k))) w) ∈ tower Y := by
  let g := f * (Polynomial.X - Polynomial.C (k:ℂ))
  have eg (j : ℕ) : g.eval (j:ℂ) = f.eval (j:ℂ) * ((j-k:ℕ):ℂ) := by
    unfold g
    rw [Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C]
    by_cases hj : j < k
    · rw [hf _ hj,zero_mul,zero_mul]
    · rw [Nat.cast_sub (le_of_not_gt hj)]
  have hg (j : ℕ) (hj : j < k+1) : g.eval (j:ℂ) = 0 := by
    rw [eg,Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp hj),Nat.cast_zero,mul_zero]
  have e : (fun j : ℕ => f.eval (j:ℂ) • mult (region.along d (a * Y^(j-k))) w) =
      (fun j : ℕ => f.eval (j:ℂ) • mult (region.along d a * Y^(j-k)) w) +
      (fun j : ℕ => g.eval (j:ℂ) • mult (a * region.along d Y * Y^(j-(k+1))) w) := by
    funext j
    simp only [Pi.add_apply,tower_power_mult,LinearMap.add_apply,LinearMap.smul_apply,
      smul_add,smul_smul,eg,Nat.sub_sub]
  rw [e]
  exact (tower Y).add_mem (tower_term _ _ _ _ _ hf) (tower_term _ _ _ _ _ hg)

#print axioms tower_shift_along
#print axioms tower_along_pow
#print axioms tower_power_mult
#print axioms tower_along

end ADM.Quantum.Response.Order
