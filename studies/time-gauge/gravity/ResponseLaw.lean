import ResponseDynamics

/-! # Large-volume commutator theorem for the original ADM constraints -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology

theorem probe_fixed (t : ℝ) (f : R) : conj t (mult (probe f)) = mult (probe f) := by
  rw [conj_mult]
  apply mult_by_value
  intro z
  rw [pull_value]
  apply congrArg avg
  simp only [probe,Weight.smearedHalf,map_mul,Region.read_const,read_scalar,mul_assoc]
  exact congrArg (f * ·) (path_channel z t)

theorem conjugate_word (t : ℝ) (u : Interaction) (Λ : ℝ) (rs : List R) (f : R) :
    word (scaled t u Λ) (mult (probe f)) rs =
    (ex t)^rs.length • conj t (word (Half.halfH u Λ) (mult (probe f)) rs) := by
  induction rs with
  | nil => rw [word,word,List.length_nil,pow_zero,one_smul,probe_fixed]
  | cons r rs ih =>
    rw [word,ih,word,List.length_cons,pow_succ,act,act,scaled,
      left_smul,right_smul,conj_smul,conj_br,smul_smul (ex t),
      mul_comm (ex t),smul_comm Complex.I]

variable {u : Interaction} {κ b d : ℝ}

def exponent (b : ℝ) : ℝ := if b = 0 then 4/3 else 1

theorem exponent_pos (b : ℝ) : 0 < exponent b := by unfold exponent; split <;> norm_num

theorem expansion (h : Model u κ b d) {A : Op} (a : Degree 0 A) (rs : List R) :
    Series (exponent b) (fun t => word (scaled t u 0) A rs - word (core κ) A rs) := by
  apply Error.series
  refine nested h a rs ?_ ?_
  · unfold exponent
    split <;> norm_num
  · by_cases hb : b = 0
    · exact Or.inl hb
    · exact Or.inr (by rw [exponent,if_neg hb])

theorem limit (h : Model u κ b d) {A : Op} (a : Degree 0 A) (rs : List R) :
    Reaches (fun t => word (scaled t u 0) A rs) (word (core κ) A rs) :=
  Reaches.of_sub ((expansion h a rs).limit (exponent_pos b))

theorem response (h : Model u κ b d) (rs : List R) (f : R) :
    let W := word (Half.halfH u 0) (mult (probe f)) rs
    let Q := word (core κ) (mult (probe f)) rs
    Reaches (fun t => (ex t)^rs.length • conj t W) Q ∧
    ∃ B : Op, Reaches (fun t => ex (exponent b * t) • ((ex t)^rs.length • conj t W - Q)) B := by
  constructor
  · simpa only [conjugate_word] using limit h (Degree.multiplier (probe f)) rs
  · simpa only [conjugate_word] using (expansion h (Degree.multiplier (probe f)) rs).first

theorem proper_second (h : Model u κ b d) (p : Wave) (z : Q) (f : R) :
    let r := sigma z
    let W := word (Half.halfH u 0) (mult (probe f)) [r,r]
    Tendsto (fun t => (ex t)^2 * (W (pre (-t) p)).val (path z t)) atTop
      (𝓝 (-(κ:ℂ) * (mult (probe f) p).val z)) := by
  have v := (response h [sigma z,sigma z] f).1 p z
  rw [← position_probe,core_second κ _ _ (basic_const f)] at v
  have e : region.calculus.value z (field (times (sigma z) (times (sigma z) (region.constant f)))) =
      region.calculus.value z (probe f) := by
    apply congrArg avg
    simp only [field,times,probe,Weight.smearedHalf,map_mul,lapse_unit,one_mul]
  simp only [position,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mult_apply,e,conj_act,List.length_cons,List.length_nil] at v
  dsimp only
  rw [mult_apply]
  exact v

#print axioms probe_fixed
#print axioms conjugate_word
#print axioms expansion
#print axioms limit
#print axioms response
#print axioms proper_second

end ADM.Quantum.Response
