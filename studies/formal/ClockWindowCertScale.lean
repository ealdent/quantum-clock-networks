import Formal.ClockWindowCertReflect

/-!
Pull a zero complex moment at unit coupling back by t ↦ t/a.
Either sign of each gap is covered by conjugation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

open scoped ComplexConjugate

variable {p t : A → ℝ}

theorem scale (h : a ≠ 0) (x t : ℝ) : rotation (a*x) (t/a) = rotation x t := by
  have j : a*x*(t/a) = x*t := by field_simp
  rw [rotation,rotation,j]

theorem pull (h : a ≠ 0) (c : Covers E 1 ω)
    (f : ∑ i, p i • point ω (t i) = 0) (i j : I) (q : i ≠ j) :
    ∑ k, (p k:ℂ) * rotation (a*(E i-E j)) (t k/a) = 0 := by
  obtain ⟨g,b⟩ := c i j q
  have m := congrFun f g
  simp only [sum_apply,Pi.smul_apply,Complex.real_smul,point,Pi.zero_apply] at m
  simp only [scale h]
  simp only [one_mul] at b
  rcases b with d|d
  · rwa [d] at m
  have n := congrArg (conj : ℂ → ℂ) m
  simpa only [map_sum,map_mul,Complex.conj_ofReal,d,flip_time,neg_neg,map_zero] using n

theorem bound (h : a ≠ 0) {t : ℝ} (x : t ∈ Set.Icc (-r) r) :
    t/a ∈ Set.Icc (-(r/|a|)) (r/|a|) := by
  have j : |t/a| ≤ r/|a| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (abs_le.mpr x) (abs_pos.mpr h).le
  exact abs_le.mp j

theorem sufficient [Fintype G] (h : a ≠ 0) (c : Covers E 1 ω) (f : feasible ω r) :
    ∃ (J : Type) (_ : Fintype J) (R : Rule E a J),
      Fintype.card J ≤ 2 * Fintype.card G + 1 ∧ Function.Injective R.time ∧
      ∀ i, R.time i ∈ Set.Icc (-(r/|a|)) (r/|a|) := by
  obtain ⟨J,k,z,p,m,e,u,v,y⟩ := eq_pos_convex_span_of_mem_convexHull (symmetric f)
  have d (i : J) : ∃ t ∈ Set.Icc (-r) r, point ω t = z i := m (Set.mem_range_self i)
  choose t b w using d
  have q : ∑ i, p i • point ω (t i) = 0 := by simp_rw [w,y]
  refine ⟨J,k,⟨fun i => t i/a,p,u,v,pull h c q⟩,?_,?_,fun i => bound h (b i)⟩
  · have j := e.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [Module.finrank_pi_fintype ℝ (M:=fun _ : G => ℂ)] at j
    simpa [Complex.finrank_real_complex,mul_comm] using j
  · intro i j s
    have r : t i = t j := (div_left_inj' h).mp s
    exact e.injective ((w i).symm.trans ((congrArg (point ω) r).trans (w j)))

end ClockNetwork.WindowCert
