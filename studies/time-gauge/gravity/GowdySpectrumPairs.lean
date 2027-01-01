import GowdySpectrumPort

/-!
# The Hilbert–Schmidt estimate for pair creation

The individual coefficients of the regularized operator have a
`1/leak²` factor. In the commutator these cancel, leaving the multiplier
`1 + keep²`, bounded independently of the regularization.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048



def gain (A : Prescription) (n i : ℕ) : ℂ :=
  2 * (A.F i).pair / (leak n i : ℂ)^2

def spill (A : Prescription) (n i : ℕ) : ℂ :=
  2 * (A.F i).pair * (1+(keep n i:ℂ)^2)

theorem gain_sum (A : Prescription) (n : ℕ) :
    Summable fun i => ‖gain A n i‖^2 := by
  apply (summable_nat_add_iff n).mp
  refine ((summable_nat_add_iff n).mpr (A.pair.mul_left (2^2))).congr fun i => ?_
  have h : keep n (i+n) = 0 := if_neg (not_lt.mpr (Nat.le_add_left n i))
  simp [gain,leak,h,mul_pow]

theorem spill_le (A : Prescription) (n i : ℕ) :
    ‖spill A n i‖^2 ≤ 16 * ‖(A.F i).pair‖^2 := by
  have h : 0 ≤ 1 + (keep n i)^2 := by positivity
  have e : ‖(1:ℂ)+(keep n i:ℂ)^2‖ = 1 + (keep n i)^2 := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  rw [spill,norm_mul,norm_mul,e,Complex.norm_ofNat]
  have h0 : (1+keep n i^2)^2 ≤ (2:ℝ)^2 :=
    pow_le_pow_left₀ h (by linarith [keep_sq_lt n i]) _
  calc
    _ = 4 * ‖(A.F i).pair‖^2 * (1+keep n i^2)^2 := by ring
    _ ≤ 4 * ‖(A.F i).pair‖^2 * 2^2 := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = _ := by ring

theorem spill_sum (A : Prescription) (n : ℕ) :
    Summable fun i => ‖spill A n i‖^2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (spill_le A n) (A.pair.mul_left 16)

def margin (A : Prescription) := Real.sqrt (16 * ∑' i, ‖(A.F i).pair‖^2)

theorem margin_nonneg (A : Prescription) : 0 ≤ margin A := Real.sqrt_nonneg _

theorem spill_norm (A : Prescription) (n : ℕ) : ‖pairs (spill A n)‖ ≤ margin A := by
  rw [margin,←Real.sqrt_sq (norm_nonneg (pairs _)),pairs_norm (spill_sum A n)]
  apply Real.sqrt_le_sqrt
  rw [← tsum_mul_left]
  exact (spill_sum A n).tsum_le_tsum (spill_le A n) (A.pair.mul_left 16)

def create (A : Prescription) (n : ℕ) := read n (pairs (gain A n))
def mix (A : Prescription) (n : ℕ) := read n (pairs (spill A n))

theorem mix_bound (A : Prescription) (n : ℕ) (x : Sector) : ‖mix A n x‖ ≤ margin A * ‖x‖ :=
  (read_bound _ _ _).trans (mul_le_mul_of_nonneg_right (spill_norm A n) (norm_nonneg x))

theorem read_pairs (n : ℕ) {u : ℕ → ℂ} (hu : Summable fun i => ‖u i‖^2)
    (z : Modes) {N : ℕ} (hz : ∀ i ≥ N, z.val i = origin) :
    read n (pairs u) (gen z) =
      (∑ i ∈ Finset.range N, conj (u i) * ((leak n i:ℂ)^2 * quad (z.val i) / 4))
       • D n (gen z) := by
  rw [read_gen,D_gen,env,pairs_local hu (damp (leak n) z) (N := N)
    (fun i hi => damp_zero _ _ (hz i hi)),smul_smul]
  simp only [damp,quad_scale]

theorem create_apply (A : Prescription) (n : ℕ) (z : Modes) {N : ℕ}
    (hz : ∀ i ≥ N, z.val i = origin) :
    create A n (gen z) =
      (∑ i ∈ Finset.range N, conj (A.F i).pair / 2 * quad (z.val i)) • D n (gen z) := by
  rw [create,read_pairs n (gain_sum A n) z hz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (leak n i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (leak_pos n i).ne'
  rw [gain,map_div₀,map_mul,map_pow,map_ofNat,Complex.conj_ofReal]
  field_simp
  ring

theorem mix_apply (A : Prescription) (n : ℕ) (z : Modes) {N : ℕ}
    (hz : ∀ i ≥ N, z.val i = origin) :
    mix A n (gen z) =
      (∑ i ∈ Finset.range N, conj (A.F i).pair / 2 * (1-(keep n i:ℂ)^4) * quad (z.val i))
        • D n (gen z) := by
  rw [mix,read_pairs n (spill_sum A n) z hz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (leak n i:ℂ)^2 + (keep n i:ℂ)^2 = 1 := by exact_mod_cast split_sq n i
  rw [spill,map_mul,map_mul,map_ofNat,map_add,map_one,map_pow,Complex.conj_ofReal]
  linear_combination (conj (A.F i).pair / 2 * (1 + (keep n i:ℂ)^2) * quad (z.val i)) * h

#print axioms create_apply
#print axioms mix_apply
#print axioms mix_bound
end ADM.Gowdy.Operator.Spectrum.Regular
