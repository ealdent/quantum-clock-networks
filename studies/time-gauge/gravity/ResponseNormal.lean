import ResponseParts

/-! # The scaled, untruncated Einstein–scalar normal at every finite scale -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def core (κ : ℝ) (r : R) : Op := kinetic r + mass κ r

def remnant (d : ℝ) (r : R) : Op := gravity r + fourth d r

def source (Λ : ℝ) (r : R) : Op := coeffOp (2*Λ) (Weight.smearedHalf r)

def scaled (t : ℝ) (u : Interaction) (Λ : ℝ) (r : R) : Op :=
  ex t • conj t (Half.halfH u Λ r)

def Model (u : Interaction) (κ b d : ℝ) := u.val = (potential κ b d).val

theorem quartic_model (m d : ℝ) : Model (Interaction.quartic m d) (m^2) 0 d :=
  (potential_quartic m d).symm

variable {u : Interaction} {κ b d : ℝ}

theorem cosmological (h : Model u κ b d) (Λ : ℝ) (r : R) :
    Half.generator (Half.effective u Λ) r =
      Half.generator (Half.effective (potential κ b d) 0) r +
      (2*Λ) • monomial r 0 := by
  unfold Model at h
  simp only [Half.generator,Half.effective,Interaction.plus,Interaction.const,
    mul_zero,h,constR,map_zero,add_zero,monomial,pow_zero,mul_one,Algebra.smul_def]
  ring

theorem source_eq (Λ : ℝ) (r : R) (t : ℝ) :
    ex t • conj t (mult ((2*Λ) • monomial r 0)) = ex (2*t) • source Λ r := by
  rw [normalize_mono,Nat.cast_zero,sub_zero,monomial,pow_zero,mul_one]
  rfl

/-- The lapse is half-weight. All local coefficient fields still vary
inside products and commutators. -/
theorem normal_eq (h : Model u κ b d) (Λ : ℝ) (r : R) (t : ℝ) :
    scaled t u Λ r =
      ex (2*t) • source Λ r + ex (2/3*t) • mult (curve r) + core κ r +
        ex (-t) • cubic b r + ex (-4/3*t) • mult (gradTerm r) +
        ex (-2*t) • remnant d r := by
  rw [scaled,Half.halfH_base,Half.split_halfU,cosmological h,mult_add,mult_add,
    conj_add,conj_add,conj_add,smul_add,smul_add,smul_add,normalize_kinetic,
    potential_conj,normalize_interaction,source_eq,remnant,core,smul_add]
  abel

theorem source_zero (r : R) : source 0 r = 0 := by
  rw [source,coeffOp,mul_zero,Complex.ofReal_zero,zero_smul]

theorem critical_eq (h : Model u κ b d) (r : R) (t : ℝ) :
    scaled t u 0 r =
      ex (2/3*t) • mult (curve r) + core κ r + ex (-t) • cubic b r +
        ex (-4/3*t) • mult (gradTerm r) + ex (-2*t) • remnant d r := by
  rw [normal_eq h,source_zero,smul_zero,zero_add]

#print axioms quartic_model
#print axioms cosmological
#print axioms source_eq
#print axioms normal_eq
#print axioms critical_eq

end ADM.Quantum.Response
