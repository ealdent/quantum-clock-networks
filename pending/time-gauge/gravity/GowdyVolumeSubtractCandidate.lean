import GowdyVolumeSubtractRelative

/-! # Testing a general scalar modification of the volume history

A continuous scalar defines a unitary evolution by its reciprocal phase
whether or not it preserves positivity. In this form one can test the
probability cone without assuming the conclusion. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 350000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)

variable (A : Model E) (g : ℝ → ℝ)

def adjusted (a b : ℝ) : Op (Kin E) :=
  ((dynamics A).U a b).trans (run (-(∫ t in a..b, g t)))

def shifted (a b : ℝ) : Op (Kin E) :=
  (adjusted A g a b).trans (W 0 ((3:ℝ)/4*(b-a)))

/-- The test uses the geometric threshold with the full linear drift. -/
def Floor : Prop := ∀ a b : ℝ, a ≤ b → ∀ c : ℝ, ∀ x : Kin E,
  mass (c + 3/4*(b-a)) (shifted A g a b x) ≤ mass c x

theorem shifted_mass (a b c : ℝ) (x : Kin E) :
    mass (c + 3/4*(b-a)) (shifted A g a b x) = mass c (adjusted A g a b x) := by
  rw [mass,shifted,LinearIsometryEquiv.trans_apply,← VolumeShift.shift_fourier,
    left_shift,add_sub_cancel_right,LinearIsometryEquiv.norm_map]
  rfl

theorem run_boost (s t : ℝ) (x : Kin E) :
    W 0 s (run t x) = run t (W 0 s x) := by
  apply Lp.ext
  filter_upwards [ArealFree.W_ae 0 s (run t x),run_ae t (W 0 s x),
    run_ae t x,ArealFree.W_ae 0 s x] with k h h' e he
  refine h.trans (Eq.trans ?_ h'.symm)
  rw [zero_div,sub_zero,e,he,zero_div,sub_zero,smul_comm]

theorem shifted_eq (a b : ℝ) (x : Kin E) :
    shifted A g a b x = run (-(∫ t in a..b, g t)) ((history A).U a b x) := by
  have he : (history A).U a b x = total A a b x := rfl
  rw [he,total,shifted,adjusted,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply]
  exact run_boost ((3:ℝ)/4*(b-a)) (-(∫ t in a..b, g t)) ((dynamics A).U a b x)

theorem shifted_ae (a b : ℝ) (x : Kin E) :
    ⇑(shifted A g a b x) =ᵐ[volume]
      fun k => phase ((∫ t in a..b, g t)/k) • (history A).U a b x k := by
  rw [shifted_eq]
  simpa only [neg_neg] using run_ae (-(∫ t in a..b, g t)) ((history A).U a b x)

theorem adjusted_self (a : ℝ) (x : Kin E) : adjusted A g a a x = x := by
  rw [adjusted,LinearIsometryEquiv.trans_apply,intervalIntegral.integral_same,neg_zero,
    run_zero,(dynamics A).self]

theorem run_total (a b t : ℝ) (x : Kin E) :
    (history A).U a b (run t x) = run t ((history A).U a b x) := by
  have he (y : Kin E) : (history A).U a b y = total A a b y := rfl
  rw [he,he]
  apply Lp.ext
  filter_upwards [total_ae A a b (run t x),run_ae t (total A a b x),
    run_ae t x,total_ae A a b x] with k h h' e hv
  refine h.trans (Eq.trans ?_ h'.symm)
  rw [e,hv,map_smul,smul_comm]

theorem shifted_comp (hg : Continuous g) (a b c : ℝ) (x : Kin E) :
    shifted A g b c (shifted A g a b x) = shifted A g a c x := by
  rw [shifted_eq,shifted_eq,shifted_eq,run_total,(history A).comp,← run_add,
    ← neg_add,add_comm (∫ t in b..c, g t),
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a b)
      (hg.intervalIntegrable b c)]

theorem run_joint : Continuous (fun p : ℝ × Kin E => run p.1 p.2) :=
  (dynamics (scalar E)).joint.comp (continuous_const.prodMk continuous_id)

theorem shifted_joint (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ × Kin E => shifted A g p.1 p.2.1 p.2.2) := by
  let F (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s =>
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).continuousAt
  have he (a b : ℝ) : (∫ t in a..b, g t) = F b - F a :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b))
  rw [show (fun p : ℝ × ℝ × Kin E => shifted A g p.1 p.2.1 p.2.2) =
      (fun p => run (-(F p.2.1 - F p.1)) ((history A).U p.1 p.2.1 p.2.2)) by
    funext p; rw [shifted_eq,he]]
  exact run_joint.comp (((hc.comp continuous_snd.fst).sub (hc.comp continuous_fst)).neg.prodMk
    (history A).joint)

def candidate (hg : Continuous g) : Dynamics (Kin E) where
  U := shifted A g
  self a x := by rw [shifted_eq,intervalIntegral.integral_same,neg_zero,run_zero,(history A).self]
  comp := shifted_comp A g hg
  joint := shifted_joint A g hg

theorem Cut.shifted_eq_history {B : Model E} (d : Cut B) (a b : ℝ) (x : Kin E) :
    shifted B d.amount a b x = (history d.model).U a b x := by
  rw [shifted_eq,d.history_eq,Cut.action]

theorem Cut.floor {B : Model E} (d : Cut B) : Floor B d.amount := by
  intro a b hab c x
  have e : mass (c+3/4*(b-a)) ((history d.model).U a b x) ≤ mass c x := by
    unfold mass
    exact d.cone a b c hab x
  exact (congrArg (mass (c+3/4*(b-a))) (d.shifted_eq_history a b x)).le.trans e

#print axioms adjusted
#print axioms shifted
#print axioms Floor
#print axioms shifted_mass
#print axioms run_boost
#print axioms shifted_ae
#print axioms shifted_eq
#print axioms adjusted_self
#print axioms run_total
#print axioms shifted_comp
#print axioms run_joint
#print axioms shifted_joint
#print axioms candidate
#print axioms Cut.shifted_eq_history
#print axioms Cut.floor

end ADM.Gowdy.VolumeSubtract
