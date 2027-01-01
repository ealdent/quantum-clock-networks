import TorusQuadraticSingularTransport
import TorusGravitonTight

/-! A bounded, adjoint-stable, one-site witness of the signed local sector. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}

variable {P : End}

theorem restricted_supported (i : Site) (n m : ℕ) : Supported {i} (restricted i n m) := by
  refine ⟨Pair.E i n m,restricted_apply i n m,?_⟩
  intro j hj p q
  exact (Pair.slots_commute (hj i (Finset.mem_singleton_self _) true).symm n m p q).mul_left
    (Pair.slots_commute (hj i (Finset.mem_singleton_self _) false).symm n m p q)

theorem down_supported (i : Site) (N : ℕ) : Supported {i} (down i N) := by
  induction N with
  | zero => simpa [down] using zero_supported {i}
  | succ N ih =>
    rw [down,Finset.sum_range_succ]
    exact ih.add (restricted_supported i N (N+1))

theorem down_star_supported (i : Site) (N : ℕ) : Supported {i} (star (down i N)) := by
  rw [ContinuousLinearMap.star_eq_adjoint,Pair.down_adjoint]
  induction N with
  | zero => simpa using zero_supported {i}
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (restricted_supported i (N+1) N)

/-- A single pair, though the local occupation resolution grows. -/
def probe (n : ℕ) : End := down (high n) n

theorem probe_bound (n : ℕ) : ‖probe n‖ ≤ 1 := down_norm _ _

theorem probe_local (n : ℕ) :
    Supported {high n} (probe n) ∧ Supported {high n} (star (probe n)) :=
  ⟨down_supported _ _,down_star_supported _ _⟩

theorem shifted_supported (hp : Supported S P) (z : ℂ) :
    Supported S (P - z • 1) := by
  rw [sub_eq_add_neg,← neg_smul z (1 : End)]
  exact hp.add ((unit_supported S).scale _)

theorem shifted_apply (s c : ℝ) (S : Finset Site) (t : ℝ) (P : End) (z : ℂ)
    (x : ↥neutral) :
    transport s c S 0 t (P - z • 1) x = transport s c S 0 t P x - z • x := by
  rw [sub_eq_add_neg,← neg_smul z (1 : End),transport_add,transport_scale,transport_one,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,neg_smul z x,sub_eq_add_neg]

theorem shifted_limit (w : Window u a) (ρ : TorusQuantum.Width)
    (hm : Matched s β) (hp : Supported S P) (ht : |t| ≤ a) (z : ℂ) :
    Tendsto (fun h => ‖P (Pair.state β ρ w h t) - z • Pair.state β ρ w h t‖^2)
      (𝓝[>] 0) (𝓝 (‖transport s c S 0 t P vacuum - z • vacuum‖^2)) := by
  simpa only [shifted_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply] using
    (transport_norm_limit w ρ hm (shifted_supported hp z) ht).pow 2

/-- Precise limiting defect of the lowering operator, with the last
retained pair index as the only boundary. -/
theorem down_defect (w : Window u a) (i : Site) (N : ℕ) (ht : |t| ≤ a) :
    ‖transport s c {i} 0 t (down i N) vacuum - v (gain s c i) t • vacuum‖ ≤
      ‖v (gain s c i) t‖^(N+1) := by
  let ρ : TorusQuantum.Width := ⟨1,one_pos⟩
  have hm : Matched s (Pair.frame s) := fun _ => rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,show (N+1)*2 = 2*N+2 by omega]
  have hl := shifted_limit w ρ hm (down_supported i N) ht (v (gain s c i) t)
  by_contra! hbad
  generalize hn : ‖v (gain s c i) t‖ ^ (2*N+2) = y at *
  generalize hx : ‖transport s c {i} 0 t (down i N) vacuum -
    v (gain s c i) t • vacuum‖^2 = R at *
  let ε := (R-y)/(3*(N:ℝ)+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  have ha : y + 3*(N:ℝ)*ε < R := by
    have hh := mul_div_cancel₀ (R-y) (by positivity : 3*(N:ℝ)+1 ≠ 0)
    change (3*(N:ℝ)+1)*ε = R-y at hh
    linarith only [hh,he]
  obtain ⟨h,h₁,h₂⟩ := ((hl.eventually (lt_mem_nhds ha)).and
    (Pair.down_limit w ρ hm i N ε he)).exists
  have h₃ := h₂ t ht
  rw [hn] at h₃
  exact (not_lt.mpr h₃) h₁

#print axioms probe_local
#print axioms shifted_limit
#print axioms down_defect
end ADM.Quantum.Osgood.Quadratic.Singular
