import LapseMatchNextEnergy

/-! # An order-zero imaginary or auxiliary current cannot repair the bracket -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {u : Study R E} {l m : R} {J : Cut E}

def FiniteCurrent (J : Cut E) (u : Study R E) (l m : R) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Uniform p B →
    ‖J.drop (u.velocity l p)‖ ≤ C ∧ ‖J.drop (u.velocity m p)‖ ≤ C

theorem FiniteCurrent.swap (h : FiniteCurrent J u l m) : FiniteCurrent J u m l := by
  intro B hB
  obtain ⟨C,hC,he⟩ := h B hB
  exact ⟨C,hC,fun p hp => (he p hp).symm⟩

/-- Only a lower bound is required for the discarded contribution. -/
def LowerFlux (s : Array 1 E) :=
  ∃ C : ℝ, ∀ᶠ N in atTop, -(C * (1 + Band.harmonic N)) ≤ Band.fluxSum s N

theorem lower_edge {s : Array 1 E} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, -C ≤ s.skew (ray n) 0) : LowerFlux s := by
  refine ⟨C,Eventually.of_forall fun N => ?_⟩
  rw [mul_add,mul_one,neg_add]
  apply add_le_of_nonpos_of_le (neg_nonpos.mpr hc)
  rw [Band.harmonic,mul_sum,← sum_neg_distrib]
  apply sum_le_sum
  intro n _
  rw [← mul_div_assoc,mul_one,← neg_div]
  exact div_le_div_of_nonneg_right (h n) (Band.r_pos _).le

theorem lower_cross {C : ℝ} (hc : 0 ≤ C) {p q : R}
    (hp : ‖J.drop (u.hit l p)‖ ≤ C ∧ ‖J.drop (u.hit m p)‖ ≤ C)
    (hq : ‖J.drop (u.hit l q)‖ ≤ C ∧ ‖J.drop (u.hit m q)‖ ≤ C) :
    -(2*C^2) ≤ cross J.drop u l m p q := by
  have hr {x y : E} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : |realPair x y| ≤ C^2 := by
    rw [sq]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul hx hy (norm_nonneg _) hc))
  rw [cross]
  linarith only [(abs_le.mp (hr hp.1 hq.2)).1,(abs_le.mp (hr hp.2 hq.1)).2]

theorem from_lower {s : Array 1 E} (hr : Rises (view J.keep s))
    (hl : LowerFlux (view J.drop s)) : Rises s := by
  obtain ⟨A,hA⟩ := hl
  intro C
  filter_upwards [hr (C+A),hA] with N hp hq
  rw [← split_flux J s N]
  linarith only [hp,hq]
end

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

variable (P : Patch l m) {J : Cut (Torus.State μ F)}

theorem retained_rise (h : One.Readout u A) (hc : Contact u d l κ)
    (ha : Separates J u l m) (hv : 0 < strength P d u.ψ.val κ) :
    Rises (view J.keep (P.probes u)) := by
  intro C
  filter_upwards [beats hv (fixed_nn P u) (mark_nn P u) C] with N hn
  by_contra! he
  exact hn.not_ge ((retained_energy P h hc ha N).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
       (by norm_num))) (mark_nn P u)))

theorem finite_lower (h : One.Readout u A) (hb : FiniteCurrent J u l m) :
    LowerFlux (view J.drop (P.probes u)) := by
  obtain ⟨B,hb',hB⟩ := uniform P.w
  obtain ⟨C,hc,hC⟩ := hb B hb'
  let D := C + B*‖u.H l u.ψ‖ + B*‖u.H m u.ψ‖
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ (p : R) (hp : Uniform p B) (a : R) (ha : ‖J.drop (u.velocity a p)‖ ≤ C) :
      ‖J.drop (u.hit a p)‖ ≤ C + B * ‖u.H a u.ψ‖ := by
    rw [show u.hit a p = u.velocity a p + u.base a p from (sub_add_cancel _ _).symm,
      map_add]
    exact (norm_add_le _ _).trans (add_le_add ha ((J.drop_le _).trans (h.norm _ hb' hp)))
  have h₂ (p : R) (hp : Uniform p B) :
      ‖J.drop (u.hit l p)‖ ≤ D ∧ ‖J.drop (u.hit m p)‖ ≤ D := by
    have hL := h₁ p hp l (hC p hp).1
    have hM := h₁ p hp m (hC p hp).2
    unfold D
    exact ⟨hL.trans (le_add_of_nonneg_right (by positivity)),
      by linarith only [hM,mul_nonneg hb' (norm_nonneg (u.H l u.ψ))]⟩
  have he (n j : ℕ) := lower_cross hd (h₂ _ (bound_S P hB n)) (h₂ _ (bound_C P hB j))
  apply lower_edge (C:=8*D^2) (by positivity)
  intro n
  rw [patch_edge]
  linarith only [he n n,he n (n+1),he (n+1) n,he (n+1) (n+1)]

theorem rise (h : One.Readout u A) (hl : Contact u d l κ)
    (ha : Separates J u l m) (hb : FiniteCurrent J u l m)
    (hv : 0 < strength P d u.ψ.val κ) : Rises (P.probes u) :=
  from_lower (retained_rise P h hl ha hv) (finite_lower P h hb)

variable [CompleteSpace F]

/-- Canonical choice, determined by the tested velocities themselves. -/
theorem finite_rise (h : One.Readout u A) (sl : Rows u l) (sm : Rows u m)
    (hl : Contact u d l κ) (hm : Contact u d m κ)
    (hb : FiniteCurrent (remove (Misses u l m)) u l m)
    (hv : 0 < strength P d u.ψ.val κ) : Rises (P.probes u) :=
  rise P h hl (separate h sl sm hl hm) hb hv

#print axioms FiniteCurrent.swap
#print axioms lower_edge
#print axioms lower_cross
#print axioms from_lower
#print axioms retained_rise
#print axioms finite_lower
#print axioms rise
#print axioms finite_rise

end ADM.LapseShell.Dual.Split
