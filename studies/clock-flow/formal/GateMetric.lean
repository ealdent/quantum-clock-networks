import ClockFlow.DomainGate

/-! Estimate actual unitary errors in graph norm, then pass from
the local approximations to any fixed ideal finite operation. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}

variable {g : Graph G E}

theorem shift (m : CayleyData g B S s) (p : CayleyData g K R r) (x : G) :
    ‖step S x-step R x‖ ≤ 2*(1+s)*‖B (R x)-K (R x)‖ := by
  have e : S x-R x-I • B (S x-R x)=I • (B (R x)-K (R x)) := by
    rw [map_sub,smul_sub,smul_sub]
    linear_combination (norm := abel) m.solves x - p.solves x
  have t := m.control (S x-R x)
  rw [e,norm_smul,norm_I,one_mul] at t
  rw [step,step,sub_sub_sub_cancel_right,← smul_sub,norm_smul,Complex.norm_ofNat]
  linarith

def Approx {X Y : Type*} [PseudoMetricSpace Y] (S : Set (X → Y)) (f : X → Y) :=
  ∀ F : Set X, F.Finite → ∀ ε : ℝ, 0 < ε → ∃ g ∈ S, ∀ x ∈ F, dist (g x) (f x)<ε

theorem trans {X Y : Type*} [PseudoMetricSpace Y] {S T : Set (X → Y)} {f : X → Y}
    (h : Approx T f) (l : ∀ g ∈ T, Approx S g) : Approx S f := by
  intro F k ε e
  obtain ⟨p,i,v⟩ := h F k _ (half_pos e)
  obtain ⟨q,j,w⟩ := l p i F k _ (half_pos e)
  refine ⟨q,j,fun x hx => ?_⟩
  exact (dist_triangle (q x) (p x) (f x)).trans_lt (by linarith [v x hx,w x hx])

def Local (g : Graph G E) (T : Set (G → G)) (s : ℝ) :=
  {f : G → G | ∃ B S : G →ₗ[ℂ] G, f=B ∧ Nonempty (CayleyData g B S s) ∧ step S ∈ T}

theorem gate {T : Set (G → G)} (p : CayleyData g K R r) (u : 0 ≤ s)
    (h : Approx (Local g T s) K) : Approx T (step R) := by
  intro F k ε e
  have d : 0 < 2*(1+s) := by positivity
  obtain ⟨_,⟨B,S,rfl,⟨m⟩,j⟩,w⟩ := h (R '' F) (k.image _) _ (div_pos e d)
  refine ⟨step S,j,fun x hx => ?_⟩
  have a := w (R x) ⟨x,hx,rfl⟩
  rw [dist_eq_norm,lt_div_iff₀ d,mul_comm] at a
  rw [dist_eq_norm]
  exact (shift m p x).trans_lt a

end ClockFlow.Control
