import GowdyVolumeUVFixedScale

/-! # Exact bounded commutant with one detector setting per slice and frequency -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

theorem two_step_continuous (n : ℕ) (w a b r : ℝ) (x : Radiation) :
    Continuous (fun t => site ground n (twoStep w a b t r) x) := by
  have he (y : Oscillator) : Continuous (fun t => twoStep w a b t r y) := by
    simpa only [Function.comp_def] using (twoStep_joint w a b).comp
      ((continuous_id.prodMk (continuous_const (y := r))).prodMk (continuous_const (y := y)))
  simpa only [Function.comp_def] using
    (VolumeUVProduct.site_joint ground n (V := fun t => twoStep w a b t r) he).comp
      (continuous_id.prodMk (continuous_const (y := x)))

theorem Fixed.opposite (h : Fixed U S a G T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) (hG : ContinuousAt G a) (hg : G a ≠ 0)
    (n : ℕ) (r : ℝ) (x : State) :
    T (constLift (site ground n (opp r)) x) = constLift (site ground n (opp r)) (T x) := by
  obtain ⟨B,hB,hb⟩ := mem_closure_iff_seq_limit.mp hs
  have hb' : Tendsto B atTop (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall fun i => (hB i).2⟩
  let v := fun i : ℕ × ℤ => (i.2:ℝ) * G (B i.1)
  refine glue_dense T (h.locality hu hG hg hs)
    (fun j : (ℕ × ℤ) × ℝ => sandwich U a (B j.1.1) n j.2 (v j.1))
    (fun j k => site ground n (twoStep (omega k n) a (B j.1.1) j.2 (v j.1)))
    (fun j => sandwich_ae hu _ _ _ _ _)
    (fun j => respects_sandwich (h.all_now hu hs hG hg n j.2) (h.moved hu (hB j.1.1).1 n j.1.2))
    (site ground n (opp r)) ?_ ?_ x
  · intro k y
    exact continuous_prod_of_discrete_left.mpr (fun i =>
      two_step_continuous n (omega k n) a (B i.1) (v i) y)
  intro k hk
  obtain ⟨J,H,m,hd,hr⟩ := opp_coeff (omega_ne hk n) hg hb' (hG.tendsto.comp hb) r
  refine ⟨fun j => ((J j,m j),H j),?_⟩
  exact site_limit n (twoStep_opp (w := omega k n) (a := a)
    (B := B ∘ J) (H := H) (R := fun j => v (J j,m j)) hd hr)

theorem Fixed.tests_comm (h : Fixed U S a G T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) (hG : ContinuousAt G a) (hg : G a ≠ 0)
    (i : ℕ × ℝ × ℝ) (x : State) :
    T (constLift (tests i) x) = constLift (tests i) (T x) := by
  obtain ⟨n,q,p⟩ := i
  rw [tests_eq,tests_eq,h.opposite hu hs hG hg,h.all_now hu hs hG hg n q x]

theorem Fixed.multiplier (h : Fixed U S a G T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) (hG : ContinuousAt G a) (hg : G a ≠ 0) : Multiplier T :=
  VolumeUVDirect.tensor_multiplier Ω vacuum_unit tests tests_scalar T
    (h.tests_comm hu hs hG hg) (h.locality hu hG hg hs)

theorem fixed_iff (hu : Propagates U) (hs : a ∈ closure (S \ {a}))
    (hG : ContinuousAt G a) (hg : G a ≠ 0) :
    Fixed U S a G T ↔ Multiplier T := by
  refine ⟨fun h => h.multiplier hu hs hG hg,fun h => ?_⟩
  have ht : Sees U S a T := h.sees hu
  exact ⟨fun n => ht.now n _,fun b hb n => ht.later b hb n _⟩

#print axioms two_step_continuous
#print axioms Fixed.opposite
#print axioms Fixed.tests_comm
#print axioms Fixed.multiplier
#print axioms fixed_iff

end ADM.Gowdy.VolumeUV.Rigidity
