import ClockFlow.SmoothWindow

/-! Only point-strong density of bounded local selfadjoints on physical
vectors is required. The fixed-window commutator bound is independent
of the approximant. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}
variable {g : Graph G E} {U : ℝ → E ≃ₗᵢ[ℂ] E} {W Y : E → E}

def Short {X : Type*} [PseudoMetricSpace X] (f : X → X) :=
  ∀ x y, dist (f x) (f y) ≤ dist x y

theorem on_compact {X : Type*} [PseudoMetricSpace X] {f : X → X} {T : Set (X → X)}
    (u : Short f) (v : ∀ k ∈ T, Short k) (a : Approx T f)
    {C : Set X} (h : IsCompact C) (e : 0 < ε) :
    ∃ k ∈ T, ∀ z ∈ C, dist (k z) (f z) ≤ ε := by
  have i : 0 < ε/3 := by positivity
  obtain ⟨F,j,p⟩ := Metric.totallyBounded_iff.mp h.totallyBounded _ i
  obtain ⟨k,l,w⟩ := a F j _ i
  refine ⟨k,l,fun z m => ?_⟩
  obtain ⟨x,b⟩ := mem_iUnion.mp (p m)
  obtain ⟨c,d⟩ := mem_iUnion.mp b
  have r := Metric.mem_ball.mp d
  have s := v k l z x
  apply (dist_triangle (k z) (k x) (f z)).trans
  linarith [dist_triangle (k x) (f x) (f z),w x c,u x z,dist_comm x z]

variable [CompleteSpace E]

theorem window {C : Set (E → E)} {T : Set (G → G)}
    (c : Continuous (fun y : ℝ × E => U (-y.1) y.2))
    (u : Short W) (v : ∀ k ∈ C, Short k) (a : Approx C W)
    (avail : ∀ Y ∈ C, ∃ B : G →ₗ[ℂ] G, Average g U Y t B ∧
      (B : G → G) ∈ Local g T (2/t))
    (m : Average g U W t K) (p : CayleyData g K R r) (h : 0 < t) :
    Approx T (step R) := by
  apply gate (s := 2/t) p (by positivity)
  intro F j ε e
  have d : 0 < 2+2/t := by positivity
  obtain ⟨Y,f,y⟩ := on_compact u v a (finite_orbit (g := g) (t := t) c j)
    (div_pos (half_pos e) d)
  obtain ⟨B,b,k⟩ := avail Y f
  refine ⟨_,k,fun x hx => ?_⟩
  rw [dist_eq_norm]
  apply (agreement b m h hx y).trans_lt
  rw [mul_div_cancel₀ _ d.ne']
  exact half_lt_self e

end ClockFlow.Control
