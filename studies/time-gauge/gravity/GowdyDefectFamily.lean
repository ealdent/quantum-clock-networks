import GowdyDefectCombine

/-! # Counter-propagating exact vacuum harmonics -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


def K (n : ℕ) := ((n + 2 : ℕ) : ℝ)

theorem K_gt (n : ℕ) : 1 < K n := by unfold K; exact_mod_cast (by omega : 1 < n + 2)
theorem K_pos (n : ℕ) : 0 < K n := zero_lt_one.trans (K_gt n)
theorem K_gap (n : ℕ) : K n ^2 ≠ (1:ℝ)^2 := by nlinarith [K_gt n]
theorem K_limit : Tendsto K atTop atTop := by
  unfold K
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    (tendsto_atTop_add_const_right _ (2:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))

variable (A : ℝ) (n : ℕ)

def J := A^2 / 2
def low : Pair 1 := ⟨mode 1 0 A,mode 1 A 0⟩
def high : Pair (K n) := ⟨mode (K n) 0 (-A),mode (K n) (A / K n) 0⟩
def phi := (low A).q + (high A n).q
def gamma := (low A).joined (high A n)
def effective (z : ℝ × ℝ) := (low A).G z + J A * (z.1-z.2)

theorem slope_low : (low A).slope = J A := by
  simp [Pair.slope,low,Mode.angular,J]
  ring

theorem slope_high : (high A n).slope = -J A := by
  have hk := K_pos n
  simp [Pair.slope,high,Mode.angular,J]
  field_simp

theorem vacuum : Vacuum (phi A n) (gamma A n) := (low A).vacuum_sum (high A n) (K_gap n)

theorem reduced : Reduced (phi A n) (gamma A n) := (low A).together (high A n) (K_gap n)

theorem smooth_phi : Smooth2 (phi A n) := (low A).smooth_sum (high A n)

theorem smooth_gamma : Smooth2 (gamma A n) := (low A).smooth_joined (high A n)

theorem low_period (t x : ℝ) :
    (low A).q (t,x+2*Real.pi) = (low A).q (t,x) ∧
    (low A).p (t,x+2*Real.pi) = (low A).p (t,x) ∧
    (low A).u (t,x+2*Real.pi) = (low A).u (t,x) ∧
    (low A).v (t,x+2*Real.pi) = (low A).v (t,x) := by
  simp [Pair.q,Pair.p,Pair.u,Pair.v,Mode.shape,Mode.moment,Mode.gradient,
    Mode.momentGradient,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem high_period (t x : ℝ) :
    (high A n).q (t,x+2*Real.pi) = (high A n).q (t,x) ∧
    (high A n).p (t,x+2*Real.pi) = (high A n).p (t,x) ∧
    (high A n).u (t,x+2*Real.pi) = (high A n).u (t,x) ∧
    (high A n).v (t,x+2*Real.pi) = (high A n).v (t,x) :=
  Pair.periodic (n:=n+2) (high A n) t x

theorem jump_low (t x : ℝ) :
    (low A).G (t,x+2*Real.pi) = (low A).G (t,x) + 2*Real.pi*J A := by
  obtain ⟨hq,hp,_⟩ := low_period A t x
  rw [Pair.gamma_eq,Pair.gamma_eq,hq,hp,slope_low]
  ring

theorem jump_high (t x : ℝ) :
    (high A n).G (t,x+2*Real.pi) = (high A n).G (t,x) - 2*Real.pi*J A := by
  obtain ⟨hq,hp,_⟩ := high_period A n t x
  rw [Pair.gamma_eq,Pair.gamma_eq,hq,hp,slope_high]
  ring

theorem toroidal : Toroidal (phi A n) (gamma A n) := by
  apply toroidal_iff.mpr
  constructor
  · intro t _ x
    rw [phi,Pi.add_apply,Pi.add_apply,(low_period A _ _).1,(high_period A n _ _).1]
  intro t _ x
  obtain ⟨fq,fp,fu,fv⟩ := low_period A t x
  obtain ⟨gq,gp,gu,gv⟩ := high_period A n t x
  simp only [gamma,Pair.joined,Pi.add_apply,jump_low,jump_high,Pair.cross,fq,fp,fu,fv,gq,gp,gu,gv]
  ring

theorem effective_torus : Toroidal (low A).q (effective A) := by
  refine toroidal_iff.mpr ⟨fun t _ x => (low_period A t x).1,?_⟩
  intro t _ x
  simp only [effective,jump_low]
  ring

#print axioms vacuum
#print axioms toroidal
#print axioms effective_torus

end ADM.Gowdy.Defect
