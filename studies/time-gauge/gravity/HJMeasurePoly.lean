import HJMeasure

/-! # Polynomial-weighted defects in L²

A first commutator with a rapidly oscillating volume picks up
the oscillatory profile without its derivatives. This permits a
frequency-independent polynomial majorant on every fixed polynomial.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

/-- One real polynomial majorizes the entire family at all configurations. -/
def Majorized (F : ℕ → Q → ℂ) : Prop :=
  ∃ b : Poly L, ∀ k z, ‖F k z‖ ≤ Poly.ev (region.calculus.value z) b

namespace Majorized

variable {F G : ℕ → Q → ℂ}

theorem add (h : Majorized F) (g : Majorized G) : Majorized (fun k z => F k z + G k z) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨.add p q, fun k z => (norm_add_le _ _).trans (add_le_add (hp k z) (hq k z))⟩

theorem mul (h : Majorized F) (g : Majorized G) : Majorized (fun k z => F k z * G k z) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨.mul p q, fun k z => ?_⟩
  rw [norm_mul, Poly.ev_mul]
  exact mul_le_mul (hp k z) (hq k z) (norm_nonneg _) ((norm_nonneg _).trans (hp k z))

theorem const (c : ℂ) : Majorized (fun _ _ => c) :=
  ⟨.lit ‖c‖, fun _ _ => le_rfl⟩

theorem fixedReal (p : Poly L) :
    Majorized (fun _ z => (Poly.ev (region.calculus.value z) p : ℂ)) := by
  refine ⟨.add (.mul p p) (.lit 1), fun _ z => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, Poly.ev_add, Poly.ev_mul, Poly.ev_lit]
  let r := Poly.ev (region.calculus.value z) p
  change |r| ≤ r*r+1
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (r+1)], by nlinarith [sq_nonneg (r-1)]⟩

theorem fixed (p : Wave) : Majorized (fun _ z => p.val z) := by
  obtain ⟨p,q,rfl⟩ := Domain.cases _ p
  exact (fixedReal p).add ((const Complex.I).mul (fixedReal q))

private theorem avg_control (a b : R) (hb : ∀ x, |eval x b| ≤ 1) :
    |avg (b*a)| ≤ avg (a*a+1) := by
  have hs (x : Point) := (sq_le_one_iff_abs_le_one _).mpr (hb x)
  have L := avg_pos (a*a+1 + b*a) (fun x => by
    simp only [map_add, map_mul, map_one]
    nlinarith [hs x, sq_nonneg (eval x a + eval x b), sq_nonneg (eval x a)])
  have U := avg_pos (a*a+1 - b*a) (fun x => by
    simp only [map_sub, map_add, map_mul, map_one]
    nlinarith [hs x, sq_nonneg (eval x a - eval x b), sq_nonneg (eval x a)])
  rw [map_add] at L
  rw [map_sub] at U
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem local_avg (a : L) (f : ℕ → R) (hf : ∀ k x, |eval x (f k)| ≤ 1) :
    Majorized (fun k z => (avg (f k * region.read z a) : ℂ)) := by
  refine ⟨.atom (a*a+1), fun k z => ?_⟩
  change ‖(avg (f k * region.read z a) : ℂ)‖ ≤ avg (region.read z (a*a+1))
  rw [Complex.norm_real, Real.norm_eq_abs, map_add (region.read z), map_mul (region.read z), map_one (region.read z)]
  exact avg_control _ _ (hf k)

theorem mom_scale (f : R) (z : Q) (j : J) :
    region.read z (region.momenta (smearedVolume f) j) =
      f * region.read z (region.momenta metric.v j) := by
  change region.mom z (smearedVolume f) j = f * region.mom z metric.v j
  rw [volume_mom, metric_volume_mom]
  rcases j with _ | ⟨i,l⟩
  · simp [pack, volumeCovector]
  · simp only [pack, volumeCovector, Pi.smul_apply, smul_eq_mul]
    ring

theorem gamma_scale (N f : R) (b : L) (z : Q) :
    region.read z (γ N (smearedVolume f) b) = f * region.read z (γ N metric.v b) := by
  simp only [γ, normal, Region.normal_N, Region.localPair, map_sum, map_mul, mom_scale,
    Finset.mul_sum, mul_assoc]

private theorem mode_le (k : ℕ) (x : Point) : |eval x (mode k)| ≤ 1 := by
  rw [mode_eval]
  exact Real.abs_sin_le_one _

theorem gamma (N a : R) (p : Poly L) :
    Majorized (fun k z =>
      (Poly.ev (region.calculus.value z) (Poly.gamma (γ N) (.atom (tag a k)) p) : ℂ)) := by
  induction p with
  | lit r =>
    simp only [Poly.ev_gamma_lit_right, Complex.ofReal_zero]
    exact const _
  | atom b =>
    have h := local_avg (region.constant a * γ N metric.v b) mode mode_le
    change Majorized (fun k z => (avg (region.read z (γ N (smearedVolume (a*mode k)) b)) : ℂ))
    simp only [gamma_scale, mul_assoc, mul_left_comm a (mode _)]
    simpa only [map_mul, Region.read_const] using h
  | add p q hp hq =>
    simp only [Poly.ev_gamma_add_right, Complex.ofReal_add]
    exact hp.add hq
  | mul p q hp hq =>
    simp only [Poly.ev_gamma_mul_right, Complex.ofReal_add, Complex.ofReal_mul]
    exact (hp.mul (fixedReal q)).add ((fixedReal p).mul hq)

theorem comm (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) :
    Majorized (fun k z => (br (H u Λ N) (mult (tag a k)) p).val z) := by
  have e (b : L) : br (H u Λ N) (mult b) = br (gravK N) (mult b) := by
    rw [H_base, br, br, add_mul, mul_add, mult_comm]
    abel
  obtain ⟨p,q,rfl⟩ := Domain.cases _ p
  simp only [e, gravK_mul_wave, Domain.amp]
  exact (const (-2)).mul ((gamma N a p).add ((const Complex.I).mul (gamma N a q)))

#print axioms gamma
#print axioms comm
end Majorized
end ADM.Quantum.HJ.Oscillation
