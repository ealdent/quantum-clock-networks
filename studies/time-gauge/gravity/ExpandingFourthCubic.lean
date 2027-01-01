import ExpandingFourthForce

/-! # An odd interaction obstructs faster convergence already for one normal -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

theorem cubic_force (b : ℝ) :
    (br translateScalar (cubic b 1) seed).val (flat 1) = (b:ℂ) / 2 := by
  have hq : (g (flat 1)).v = 1 := by
    apply eval_ext
    intro x
    change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
    simp [det,delta]
  have hs : region.read (flat 1) halfDensity = 1 := by
    apply eval_ext
    intro x
    rw [read_halfDensity,hq,map_one,Real.sqrt_one]
  have hd : v₀ (flat 1) ((NormalField.slide 1).S (monomial 1 3)) = 3 := by
    change v₀ (flat 1) ((vertical (region.constant 1)).S (monomial 1 3)) = 3
    have e := (basic_const 1).mul basic_half
    rw [vertical_rate,Region.read_const,monomial,Weight.smearedHalf,Region.velocity_mul,
      e _ _,zero_mul,zero_add,show scalar^3 = scalar * scalar * scalar by ring]
    simp only [Region.velocity_mul,map_mul,vert_phi,read_scalar,flat_phi,Region.read_const,hs,
      one_mul,mul_one,map_add,avg_one]
    norm_num
  rw [cubic,coeffOp,right_smul,translate_mult,LinearMap.smul_apply,mult_seed,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,hd]
  push_cast
  ring

theorem force_limit (κ b d : ℝ) :
    Reaches (fun t => inputForce t κ b d) (br translateScalar (mass κ 1)) := by
  have h := (((Reaches.constant (br translateScalar (mass κ 1))).add
    (Reaches.decay (by norm_num : (-1:ℝ) < 0) (br translateScalar (cubic b 1)))).add
    (Reaches.decay (by norm_num : (-4/3:ℝ) < 0) (br translateScalar (mult (gradTerm 1))))).add
    (Reaches.decay (by norm_num : (-2:ℝ) < 0) (br translateScalar (fourth d 1)))
  simpa only [inputForce,add_zero,neg_one_mul] using h

theorem force_next (κ b d : ℝ) :
    Reaches (fun t => ex (1*t) • (inputForce t κ b d - br translateScalar (mass κ 1)))
      (br translateScalar (cubic b 1)) := by
  have h := ((Reaches.constant (br translateScalar (cubic b 1))).add
    (Reaches.decay (by norm_num : (-1/3:ℝ) < 0) (br translateScalar (mult (gradTerm 1))))).add
    (Reaches.decay (by norm_num : (-1:ℝ) < 0) (br translateScalar (fourth d 1)))
  have e (A B C D : Op) : A+B+C+D-A = B+C+D := by abel
  simp only [inputForce,e,smul_add,smul_smul,ex_add,
    show ∀ t : ℝ, 1*t + -t = 0 by intro; ring,
    show ∀ t : ℝ, 1*t + -4/3*t = -1/3*t by intro; ring,
    show ∀ t : ℝ, 1*t + -2*t = -1*t by intro; ring,ex_zero,one_smul]
  simpa only [add_zero] using h

variable {u : Interaction} {κ b d δ Λ c a : ℝ}

/-- At nonzero cubic coupling an arbitrary finite list of local tilts at
each scale cannot achieve an exponent greater than one even at r = 1. -/
theorem one_profile (h : Model u κ b d) (hb : b ≠ 0)
    (P : ℝ → List (ℂ × L)) (B : Op)
    (k : Tracks δ (fun t => stack (scaled t u Λ) (P t) 1) B) : δ ≤ 1 := by
  by_contra! hd
  have v := force_tracks (by linarith) k
  have e (t : ℝ) : scalarForce (stack (scaled t u Λ) (P t) 1) = inputForce t κ b d :=
    (force_stack h t Λ (P t)).force
  simp only [e] at v
  have h0 := (v.limit (by linarith)).unique (force_limit κ b d)
  rw [h0] at v
  have hh := (force_next κ b d).unique (before_rate v hd)
  have hc := cubic_force b
  rw [hh,LinearMap.zero_apply] at hc
  exact (div_ne_zero (Complex.ofReal_ne_zero.mpr hb) (by norm_num : (2:ℂ) ≠ 0)) hc.symm

theorem optimal (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4) :
    IsGreatest (attainable u Λ) (exponent b) := by
  by_cases hb : b = 0
  · subst b
    rw [exponent,if_pos rfl]
    exact even_optimal h hc ha
  rw [exponent,if_neg hb]
  refine ⟨⟨corrections c a,carrier κ c,fun r => corrected_tracks h hc ha r⟩,?_⟩
  rintro δ ⟨P,B,hB⟩
  exact one_profile h hb P (B 1) (hB 1)

#print axioms cubic_force
#print axioms force_next
#print axioms one_profile
#print axioms optimal

end ADM.Quantum.Response.Fourth
