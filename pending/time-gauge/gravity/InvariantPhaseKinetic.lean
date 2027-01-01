import InvariantPhaseWaves

/-! # Exact kinetic defect for every lapse

The metric contribution uses the three-dimensional trace of the volume
covector. The other term comes from the scalar component of the kinetic map.
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000
open HJ
variable {a da b db : L}

def density (N : R) (a da b db : L) : L :=
  smearedVolume N * (da*db - (3/4:ℝ) • (a*b))

theorem contraction (N : R) (z : Q) (a da b db : L) :
    Symbol.contract (covector z a da) (Symbol.A (g z) N (covector z b db)) =
      (-3/8:ℝ) • (N * region.read z a * region.read z b * (g z).v) +
      (g z).v * region.read z da * ((1/2:ℝ) • (N * region.read z db)) := by
  rw [← volume_pair,action,volume_symbol]
  simp only [Symbol.contract,covector,volumeCovector,zero_mul,add_zero]

private theorem read_sub (z : Q) (a b : L) :
    region.read z (a-b) = region.read z a - region.read z b := by
  rw [eq_sub_iff_add_eq,← map_add,show a-b+b = a by ring]

theorem gamma_weight (N : R) (z : Q) (ha : Slope a da) (hb : Slope b db) :
    2 * region.calculus.value z
      ((normal (Interaction.const 0) 0 N).N (metric.v*a) (metric.v*b)) =
    region.calculus.value z (density N a da b db) := by
  rw [((normal (Interaction.const 0) 0 N).sym z).on_atom]
  change 2 * pairing (region.mom z (metric.v*a)) ((kernel N).A z
    (region.mom z (metric.v*b))) = avg (region.read z (density N a da b db))
  rw [kernel_pairing,weighted_mom z ha,weighted_mom z hb,unpack_pack,unpack_pack,
    Symbol.test,contraction,two_mul,← map_add]
  apply congrArg avg
  apply eval_ext
  intro x
  simp only [density,smearedVolume,map_mul,map_add,read_sub,map_sub,map_smul,
    Region.read_const,read_v,smul_eq_mul]
  ring

theorem K_product (N : R) (ha : Slope a da) (hb : Slope b db) :
    K N (mult (metric.v*a) (atom (metric.v*b))) = atom (density N a da b db) := by
  have he := gravK_mul_atom N (metric.v*a) (metric.v*b)
  rw [br_apply,gravK_atom,map_zero,sub_zero] at he
  rw [K,LinearMap.neg_apply,he]
  apply Subtype.ext
  funext z
  change -((-2:ℂ) * (atom ((normal (Interaction.const 0) 0 N).N
    (metric.v*a) (metric.v*b))).val z) = (atom (density N a da b db)).val z
  rw [neg_mul,neg_neg,atom_apply,atom_apply,← gamma_weight N z ha hb,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem K_square (N : R) (h : Slope a da) :
    K N (square a) = atom (density N a da a da) := K_product N h h

def source (N : R) (n : ℕ) : L :=
  smearedVolume N * (4*scalar^2 + (n:L)^2 - (3/4:ℝ) • f^2)

theorem density_sum (N : R) (n : ℕ) :
    density N (Cn n) (dCn n) (Cn n) (dCn n) +
    density N (Sn n) (dSn n) (Sn n) (dSn n) = source N n := by
  rw [source,← slope_sq,← norm_sq,smul_add,density,density]
  simp only [pow_two]
  ring

theorem K_W (N : R) (n : ℕ) : K N (W n) = atom (source N n) := by
  rw [W,map_add,K_square N (slope_Cn n),K_square N (slope_Sn n),← atom_add,density_sum]

theorem source_difference (N : R) (n : ℕ) :
    source N (2*n) = (3*(n:ℝ)^2) • smearedVolume N + source N n := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  simp only [source,map_mul,map_add,read_sub,map_sub,map_smul,map_pow,map_ofNat,map_natCast,
    smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem K_trial (N : R) {n : ℕ} (hn : n ≠ 0) : K N (trial n) = atom (smearedVolume N) := by
  rw [trial,LinearMap.map_smul_of_tower,map_sub,K_W,K_W,source_difference,atom_add,
    atom_smul,add_sub_cancel_right,inv_smul_smul₀ (by positivity : (3*(n:ℝ)^2) ≠ 0)]

theorem gravK_trial (N : R) {n : ℕ} (hn : n ≠ 0) :
    gravK N (trial n) = -atom (smearedVolume N) := by
  have h := K_trial N hn
  rw [K,LinearMap.neg_apply] at h
  exact neg_eq_iff_eq_neg.mp h

#print axioms contraction
#print axioms gamma_weight
#print axioms K_product
#print axioms K_square
#print axioms density_sum
#print axioms K_W
#print axioms source_difference
#print axioms K_trial
#print axioms gravK_trial
end ADM.Quantum.InvariantPhase
