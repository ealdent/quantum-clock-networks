import ResponseBasic

/-! # Metric-dependent scalar translations commute with the scalar kinetic block -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

theorem scalar_variation (r : R) (z : Q) (v : R) (p q : Fields J) :
    (scalarNormal r).dA z (vert v) p q = 0 := by
  change pairing p (block (region.velocity z (coefficient r) (vert v)) q) = 0
  rw [basic_coefficient r z v,block_pair,zero_mul,mul_zero,map_zero]

theorem translation_comm {a : L} (h : Basic a) (r : R) :
    br (Calculus.D (vertical a)) (kinetic r) = 0 := by
  let u := Interaction.const 0
  let n := scalarNormal r
  let m := normal u 0 0
  have zeroA (z : Q) (p : Fields J) : m.A z p = 0 := by
    change (kernel 0).A z p = 0
    rw [scale_kernel 0]
    funext j
    exact zero_mul _
  have diff (z : Q) (p : Fields J) : (vertical a).dX z (n.A z p) = 0 := by
    exact h.derivative z (region.read z (coefficient r) * p none)
  have e : br (Calculus.D (vertical a)) (kinetic r) = Complex.I • H u 0 0 := by
    refine Calculus.DH region.locality (vertical a) n m ?_ ?_
    · intro z b c
      rw [vert_at,diff,diff,zeroA,map_zero,map_zero]
      unfold n
      rw [scalar_variation,sub_zero,sub_zero,neg_zero]
    · intro z
      change pairing (region.mom z 0) _ = -region.calculus.value z (potentialDensity u 0 0)
      rw [← region.euler,zero_velocity,map_zero]
      simp only [potentialDensity,map_zero,zero_mul,value_zero,neg_zero]
  rw [e,H_zero,smul_zero]

theorem translation_seed (a : L) : Calculus.D (vertical a) seed = 0 := by
  apply Subtype.ext
  funext z
  rw [seed,Positivity.unit,Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z = 0
  simp [Domain.amp]

theorem translation_mult (a b : L) :
    Complex.I • br (Calculus.D (vertical a)) (mult b) =
      mult ((vertical a).S b) := by
  rw [HJ.Oscillation.shift_mult,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

#print axioms scalar_variation
#print axioms translation_comm
#print axioms translation_seed
#print axioms translation_mult

end ADM.Quantum.Response
