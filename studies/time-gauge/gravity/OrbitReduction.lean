import RelativeStates
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Classify the restrictions of all regular joint solutions to the
positive rotating family. Regularity here requires a two-dimensional
derivative, not a topology on the full space of fields. -/
noncomputable section
namespace TorusSpace.Turning
open Electric.Chart.Integral
open scoped Topology

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

abbrev Psi := chart.Triad → ℂ
def restrict2 (p : Psi) (x : ℝ × ℝ) := p (frame x.1 x.2)

def smooth2 (p : Psi) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → DifferentiableAt ℝ (restrict2 p) (a,b)

def regularSolution (k : ℝ) (p : Psi) : Prop :=
  integral.solves (sector fixed) k p ∧ smooth2 p

variable {k d t : ℝ} {p : Psi}

theorem state_regular (k : ℝ) (q : ℝ → ℂ) (hq : Differentiable ℝ q) :
    regularSolution k (state k q) := by
  refine ⟨solves_all k q hq, ?_⟩
  have he : restrict2 (state k q) = fun x : ℝ × ℝ =>
      phase k (x.1^2 / 2) * q ((x.2^2 - x.1^2)/2) := by
    funext x
    rw [restrict2, state, left, label, reading_first, compare]
  rw [smooth2, he]
  intro a b _ _
  have hφ : Differentiable ℝ (phase k) := fun t =>
    ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp.differentiableAt
  exact (hφ.differentiableAt.comp (a,b) (by fun_prop :
    DifferentiableAt ℝ (fun x : ℝ × ℝ => x.1^2 / 2) (a,b))).mul
    (hq.differentiableAt.comp (a,b) (by fun_prop :
      DifferentiableAt ℝ (fun x : ℝ × ℝ => (x.2^2 - x.1^2)/2) (a,b)))

private theorem normal_line (h : live d t) (s : ℝ) :
    path d t + s • (chart.normal (scalar (speed d t))).ev (path d t) =
      frame (rad t + s * (rad t)⁻¹) (rad (t+d) + s * (rad (t+d))⁻¹) := by
  have ha := rad_pos h.1
  have hb := rad_pos h.2
  rw [path, constant_lapse, speed,
    show (rad t * rad (t+d))⁻¹ * rad (t+d) = (rad t)⁻¹ by field_simp,
    show (rad t * rad (t+d))⁻¹ * rad t = (rad (t+d))⁻¹ by field_simp]
  simp only [Prod.smul_mk, frame, Prod.mk_add_mk, add_smul, mul_smul, smul_zero, add_zero]

private theorem tangentPair {f g : ℝ → ℝ} {a b s : ℝ}
    (hf : HasDerivAt f a s) (hg : HasDerivAt g b s) :
    HasDerivAt (fun u => (f u, g u)) (a, b) s := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

theorem restricted_deriv (hp : regularSolution k p) (h : live d t) :
    HasDerivAt (fun s => p (path d s)) (-Complex.I * k * p (path d t)) t := by
  have hF := (hp.2 _ _ (rad_pos h.1) (rad_pos h.2)).hasFDerivAt
  have hv := tangentPair (rad_deriv h.1)
    ((rad_deriv h.2).comp_of_eq t ((hasDerivAt_id t).add_const d) rfl)
  have hc := hF.comp_hasDerivAt_of_eq t hv rfl
  have hl := tangentPair (((hasDerivAt_id (0:ℝ)).mul_const (rad t)⁻¹).const_add (rad t))
    (((hasDerivAt_id (0:ℝ)).mul_const (rad (t+d))⁻¹).const_add (rad (t+d)))
  have hj := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hn := (hp.1 _ (path_sector d t)).1 (scalar (speed d t))
  unfold lineEq at hn
  rw [(regular_path h).2.2, mul_one] at hn
  simp_rw [normal_line h] at hn
  simp only [one_mul, mul_one] at hc hj
  rw [← hj.unique hn]
  exact hc

def strip (k : ℝ) (p : Psi) (d t : ℝ) := phase (-k) t * p (path d t)

theorem strip_deriv (hp : regularSolution k p) (h : live d t) :
    HasDerivAt (strip k p d) 0 t := by
  have hd := ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * ((-k : ℝ) : ℂ))).cexp
  have g := hd.mul (restricted_deriv hp h)
  convert g using 1
  simp only [id_eq, Complex.ofReal_neg, Complex.ofReal_one]
  ring

theorem strip_const (hp : regularSolution k p) {u : ℝ}
    (h : live d t) (hu : live d u) : strip k p d t = strip k p d u := by
  have hv (r : ℝ) (hr : r ∈ Set.Ioi (max 0 (-d))) := strip_deriv hp (live_iff.mpr hr)
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
    (fun r hr => (hv r hr).differentiableAt.differentiableWithinAt)
    (fun {r} hr => (hv r hr).deriv) (live_iff.mp h) (live_iff.mp hu)

def reduced (k : ℝ) (p : Psi) (d : ℝ) := strip k p d (cover d).choose

theorem factor (hp : regularSolution k p) (h : live d t) :
    p (path d t) = phase k t * reduced k p d := by
  rw [reduced, ← strip_const hp h (cover d).choose_spec, strip,
    ← mul_assoc, phase_mul, add_neg_cancel]
  simp [phase]

/-- Local smooth choices of the first reading agree where both exist.
The pointwise choice in reduced need not itself be smooth. -/
theorem reduced_diff (hp : regularSolution k p) : Differentiable ℝ (reduced k p) := by
  intro d
  obtain ⟨t,h⟩ := cover d
  have he : reduced k p =ᶠ[𝓝 d] fun u => strip k p u t := by
    filter_upwards [Ioi_mem_nhds (show -t < d by linarith [h.2])] with u hu
    change -t < u at hu
    exact strip_const hp (cover u).choose_spec ⟨h.1, by linarith⟩
  have hf := hp.2 _ _ (rad_pos h.1) (rad_pos h.2)
  have ha : DifferentiableAt ℝ (fun u : ℝ => rad (t+u)) d :=
    (rad_deriv h.2).differentiableAt.comp d (differentiableAt_id.const_add t)
  have hb := (differentiableAt_const (rad t)).prodMk ha
  have hc := hf.comp d hb
  exact (hc.const_mul (phase (-k) t)).congr_of_eventuallyEq he

theorem reduced_state (k : ℝ) (q : ℝ → ℂ) : reduced k (state k q) = q := by
  funext d
  rw [reduced, strip, on_path k q (cover d).choose_spec,
    ← mul_assoc, phase_mul, neg_add_cancel]
  simp [phase]

theorem restriction_iff (k : ℝ) (q : ℝ → ℂ) :
    (∃ p, regularSolution k p ∧ ∀ d t, live d t → p (path d t) = phase k t * q d)
      ↔ Differentiable ℝ q := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hq : reduced k p = q := by
      funext d
      obtain ⟨t,h⟩ := cover d
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) ((factor hp h).symm.trans (he _ _ h))
    rw [← hq]
    exact reduced_diff hp
  · intro hq
    exact ⟨_, state_regular k q hq, fun _ _ h => on_path k q h⟩

#print axioms state_regular
#print axioms restricted_deriv
#print axioms factor
#print axioms reduced_diff
#print axioms reduced_state
#print axioms restriction_iff
end TorusSpace.Turning
