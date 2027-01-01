import ResponseKinetic

/-! # Joint dilation of each degree of the interaction -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def monomial (r : R) (n : ℕ) : L := Weight.smearedHalf r * scalar^n

def potential (κ b d : ℝ) : Interaction :=
  let x := Interaction.variableField
  let y := x.product x
  (((Interaction.const (κ/2)).product y).plus
    ((Interaction.const (b/6)).product (y.product x))).plus
      ((Interaction.const (d/24)).product (y.product y))

theorem monomial_at (z : Q) (r : R) (n : ℕ) :
    region.read z (monomial r n) = r * sigma z * phi z ^ n := by
  rw [monomial,Weight.smearedHalf,map_mul,map_mul,Region.read_const,map_pow,read_scalar]
  rfl

theorem monomial_path (z : Q) (r : R) (n : ℕ) (t : ℝ) :
    region.calculus.value (path z t) (monomial r n) =
      Real.exp ((1-n:ℝ)*t) * region.calculus.value z (monomial r n) := by
  have h : region.read (path z t) (monomial r n) =
      Real.exp ((1-n:ℝ)*t) • region.read z (monomial r n) := by
    rw [monomial_at,monomial_at,path_sigma,path_phi]
    apply eval_ext
    intro x
    simp only [map_mul,map_pow,map_smul,smul_eq_mul,mul_pow]
    rw [← Real.exp_nat_mul,show (1-n:ℝ)*t = t + n*(-t) by ring,Real.exp_add]
    ring
  exact (congrArg avg h).trans (map_smul avg (Real.exp ((1-n:ℝ)*t)) _)

theorem potential_eq (κ b d : ℝ) :
    (potential κ b d).val =
      constR L (κ/2)*scalar^2 + constR L (b/6)*scalar^3 + constR L (d/24)*scalar^4 := by
  simp only [potential,Interaction.variableField,Interaction.product,
    Interaction.plus,Interaction.const]
  ring

theorem potential_quartic (m d : ℝ) :
    (potential (m^2) 0 d).val = (Interaction.quartic m d).val := by
  rw [potential_eq]
  simp only [Interaction.quartic,Interaction.const,Interaction.plus,
    Interaction.product,Interaction.variableField,constR,zero_div,map_zero]
  ring

theorem potential_split (r : R) (κ b d : ℝ) :
    Half.generator (Half.effective (potential κ b d) 0) r =
      (κ/2) • monomial r 2 + (b/6) • monomial r 3 + (d/24) • monomial r 4 := by
  simp only [Half.generator,Half.effective,Interaction.plus,Interaction.const,
    mul_zero,potential_eq,constR,map_zero,add_zero,monomial,Algebra.smul_def]
  ring

#print axioms monomial_at
#print axioms monomial_path
#print axioms potential_eq
#print axioms potential_quartic
#print axioms potential_split

end ADM.Quantum.Response
