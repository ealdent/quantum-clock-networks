import GowdyBeamTaylor

/-! # Probing both characteristics using bounded effects at the observation area -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (Pair low high)

def direction (k d : ℝ) (t : Time) : Label := ⟨-1,-1/(2*k*t.val),0,d⟩

def angle (F : Field) (d : ℝ) (t : Time) (x : ℝ) :=
  Real.sqrt Real.pi * Real.sqrt t.val * (dt F (t.val,x) + d*dx F (t.val,x))

def branchMean (F : Field) (d : ℝ) (t : Time) :=
  (total (energy F) t.val 0 + d*charge F t.val)/circumference

/-- A known scale applied to a single yes/no probability. -/
def read (h : ℝ) (i : ℕ) (d : ℝ) (t : Time) (x : fixed) :=
  quadratic h i (direction (freq i) d t) x / Real.pi

variable {k A h d : ℝ} {f : Pair k}

theorem direction_size (hk : 1 ≤ k) (d : ℝ) (t : Time) :
    Real.sqrt (size (direction k d t)) ≤ Real.sqrt (size (direction 1 d t)) := by
  apply Real.sqrt_le_sqrt
  have ht : 0 < t.val := t.property
  have hs : 0 < k := by linarith
  simp only [size,direction,neg_div,even_two.neg_pow]
  gcongr

theorem direction_character (hk : 0 < k) (f : Pair k) (d : ℝ) (t : Time) (x : ℝ) :
    character f t (direction k d t) x = angle f.q d t x := by
  have ht : 0 < t.val := t.property
  have hs := Real.sqrt_pos.mpr ht
  rw [character,angle,f.dt_q ht,f.dx_q]
  simp only [translated,direction,Label.symp,Label.rot,coords,UV.y,UV.momentum,
    Pair.p,Pair.u,Mode.moment,Mode.gradient]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt ht.le]
  ring

theorem angle_cont {F : Field} (hf : Smooth2 F) (d : ℝ) (t : Time) :
    Continuous (angle F d t) :=
  continuous_const.mul ((Defect.spatial hf.first_t.cont t.property).add
    (continuous_const.mul (Defect.spatial hf.first_x.cont t.property)))

theorem angle_sq (F : Field) (hd : d^2 = 1) (t : Time) (x : ℝ) :
    angle F d t x ^ 2 / 2 =
      Real.pi * (energy F (t.val,x)+d*flux F (t.val,x)) := by
  simp only [angle,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt t.property.le,
    energy,flux,add_sq,hd]
  ring

theorem angle_mean {F : Field} (hf : Smooth2 F) (hd : d^2 = 1) (t : Time) :
    averageR (fun x => angle F d t x ^ 2/2) / Real.pi = branchMean F d t := by
  have he := Defect.energy_cont hf.regular t.property
  have hx := flux_continuous hf.regular t.property
  simp only [averageR,angle_sq F hd,branchMean,total,charge,circumference,zero_add]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (he.intervalIntegrable _ _)
      ((continuous_const.mul hx).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  field_simp

theorem read_difference (ha : 0 < A) (t : Time) (hd : d^2 = 1)
    (i : ℝ → ℕ) (k : ℝ → ℝ) (f : ∀ h, Pair (k h))
    (hi : ∀ h, freq (i h) ≤ wave h)
    (hf : ∀ h, Represents A h (i h) (f h))
    (hb : ∃ C : ℝ, ∀ᶠ h in small, ∀ x ∈ Set.Icc 0 circumference, |angle (f h).q d t x| ≤ C) :
    Tendsto (fun h => read h (i h) d t (ψ A h t) - branchMean (f h).q d t) small (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have H := second_moment ha t i (fun h => direction (freq (i h)) d t)
    (fun h => angle (f h).q d t) (fun h => angle_cont (f h).smooth_q d t)
    (fun h hh θ => by
      dsimp only
      rw [(hf h).small hh,(hf h).frequency,
        direction_character ((hf h).frequency ▸ freq_pos (i h))]) hi
    (fun h => direction_size (freq_one (i h)) d t) hC
  have ht := H.div_const Real.pi
  rw [zero_div] at ht
  refine ht.congr fun h => ?_
  rw [sub_div,angle_mean (f h).smooth_q hd]
  rfl

#print axioms direction_character
#print axioms angle_mean
#print axioms read_difference

end ADM.Gowdy.Beam
