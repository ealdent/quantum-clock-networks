import ExpandingFourthFrame
import ExpandingWords

/-! # Four prescribed lapse profiles obstruct any faster finite-power remainder -/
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
open Antisym

variable {δ : ℝ} {G : ℝ → R → Op} {B : R → Op}

theorem before_rate {f : ℝ → Op} (h : Series δ f) {d : ℝ} (hd : d < δ) :
    Reaches (fun t => ex (d*t) • f t) 0 := by
  induction h with
  | term A e he =>
    simp only [smul_smul,product_ex]
    exact Reaches.decay (by linarith : d + -e < 0) A
  | zero =>
    simp only [smul_zero]
    exact Reaches.constant 0
  | add _ _ h k =>
    simp only [smul_add]
    simpa only [zero_add] using h.add k

theorem rate_obstruction {A C : Op} (ha : A ≠ 0)
    (h : Tracks δ (fun t => ex (-4/3*t) • A) C) : δ ≤ 4/3 := by
  by_contra! hd
  have hc : C = 0 := (h.limit (by linarith)).unique (Reaches.decay (by norm_num) A)
  rw [hc] at h
  unfold Tracks at h
  simp only [show ∀ X : Op, X - 0 = X by intro; abel] at h
  have e := before_rate h hd
  simp only [smul_smul,product_ex,show (4/3:ℝ) + -4/3 = 0 by norm_num,zero_mul,ex_zero,one_smul] at e
  exact ha ((Reaches.constant A).unique e)

theorem calibrated_tracks (hd : 0 ≤ δ) (s f g : R)
    (h₁ : Tracks δ (fun t => G t 1) (B 1)) (hs : Tracks δ (fun t => G t s) (B s))
    (hf : Tracks δ (fun t => G t f) (B f))
    (hsf : Tracks δ (fun t => G t (s*f)) (B (s*f))) :
    Tracks δ (fun t => calibrated (G t) 1 s f 1 g) (calibrated B 1 s f 1 g) := by
  have hc (r s f a : R) (hr : Tracks δ (fun t => G t r) (B r))
      (hs : Tracks δ (fun t => G t s) (B s)) :
      Tracks δ (fun t => Antisym.cross (G t) r s f 1 a) (Antisym.cross B r s f 1 a) := by
    simp only [Antisym.cross,delta_comm]
    exact ((hr.bracket hs hd).bracket (.const _ _) hd).bracket
      ((h₁.bracket (.const _ _) hd).scale Complex.I) hd
  simp only [calibrated,measured,one_mul]
  exact ((((hc 1 s f g h₁ hs).scale 3).sub ((hc 1 s 1 (g*f) h₁ hs).scale 7)).add
    (((hc f s 1 g hf hs).add (hc 1 (s*f) 1 g h₁ hsf)).scale 2)).scale _

def Calibrates (G : ℝ → R → Op) : Prop :=
  ∀ t s f g, calibrated (G t) 1 s f 1 g = ex (-4/3*t) • mult (metricProbe 1 s f g)

/-- The same four prescribed lapses work for every family with the exact calibration.
No continuity of the coefficients of G in scale is used. -/
theorem four_profiles :
    ∃ s f : R, ∀ (G : ℝ → R → Op) (B : R → Op) (δ : ℝ), Calibrates G →
      Tracks δ (fun t => G t 1) (B 1) → Tracks δ (fun t => G t s) (B s) →
      Tracks δ (fun t => G t f) (B f) → Tracks δ (fun t => G t (s*f)) (B (s*f)) →
      δ ≤ 4/3 := by
  obtain ⟨s,f,g,hg⟩ := nonzero_read (flat 0)
  have hn : mult (metricProbe 1 s f g) ≠ 0 := by
    intro e
    have v := congrFun (congrArg Subtype.val (LinearMap.congr_fun e seed)) (flat 0)
    rw [mult_apply,seed_apply,mul_one,LinearMap.zero_apply] at v
    change (avg (region.read (flat 0) (metricProbe 1 s f g)):ℂ) = 0 at v
    rw [read_probe,Complex.ofReal_eq_zero] at v
    exact hg v
  refine ⟨s,f,?_⟩
  intro G B δ h h₁ hs hf hsf
  by_cases hd : 0 ≤ δ
  · have k := calibrated_tracks (G := G) (B := B) hd s f g h₁ hs hf hsf
    simp only [h _ s f g] at k
    exact rate_obstruction hn k
  · linarith

theorem Calibrates.bound (h : Calibrates G)
    (k : ∀ r, Tracks δ (fun t => G t r) (B r)) : δ ≤ 4/3 := by
  obtain ⟨s,f,e⟩ := four_profiles
  exact e G B δ h (k 1) (k s) (k f) (k (s*f))

theorem damped4_bound (c a m : ℝ) (u : Interaction) (Λ : ℝ)
    (h : ∀ r, Tracks δ (fun t => damped4 t c a m u Λ r) (B r)) : δ ≤ 4/3 := by
  refine Calibrates.bound ?_ h
  intro t s f g
  rw [damped4_readout,one_mul]

#print axioms before_rate
#print axioms rate_obstruction
#print axioms four_profiles
#print axioms damped4_bound

end ADM.Quantum.Response.Fourth
