import LapseMatchNextPolar
import LapseMatchNextView

/-! # The real projection retains the finite angular energy estimate -/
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
  {S : Type} [CommRing S] (J : Cut E) (t : Cayley 1 S) (u : Study S E)

def Aligned (T : E →+ E) (t : Cayley 1 S) (u : Study S E) :=
  ∃ D : S →+ E, ∀ N, t.pulse N → ∀ p, T (u.velocity N p) = D (N*p)

def reverseEdge (k : Index 1) : Two E :=
  (u.base (t.M 0) (t.w.s k) + u.base (t.M 0) (t.w.s (next k 0)) -
    (u.base t.L (t.w.c k) - u.base t.L (t.w.c (next k 0))),
   u.base t.L (t.w.s (next k 0)) - u.base t.L (t.w.s k) -
    (u.base (t.M 0) (t.w.c k) + u.base (t.M 0) (t.w.c (next k 0))))

theorem retained_edge {T : E →+ E} (h : Aligned T t u) (k : Index 1) :
    both T (t.edge u k 0) = both T (reverseEdge t u k) := by
  obtain ⟨D,hD⟩ := h
  have hL (p : S) : T (u.hit t.L p) = D (t.L*p) + T (u.base t.L p) := by
    rw [← hD _ (.inl rfl),Study.velocity,map_sub,sub_add_cancel]
  have hM (p : S) : T (u.hit (t.M 0) p) = D (t.M 0*p) + T (u.base (t.M 0) p) := by
    rw [← hD _ (.inr ⟨0,rfl⟩),Study.velocity,map_sub,sub_add_cancel]
  have he := congrArg D (t.sin k 0)
  have hf := congrArg D (t.cos k 0)
  rw [mul_add,mul_sub,map_add,map_sub] at he hf
  apply Prod.ext <;> simp only [both,Cayley.edge,reverseEdge,map_add,map_sub,hL,hM]
  · rw [← eq_sub_iff_add_eq.mp he]; abel
  · rw [← eq_sub_iff_add_eq.mp hf]; abel

omit [InnerProductSpace ℂ E] in
private theorem four (x y z w : E) :
    ‖x+y-(z-w)‖^2 ≤ 4*(‖x‖^2+‖y‖^2+‖z‖^2+‖w‖^2) := by
  have h : ‖x+y-(z-w)‖ ≤ (‖x‖+‖y‖)+(‖z‖+‖w‖) :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖x‖-‖y‖),
    sq_nonneg (‖z‖-‖w‖),sq_nonneg (‖x‖+‖y‖-(‖z‖+‖w‖))]

theorem retained_cost (h : Aligned J.keep t u) (n : ℕ) :
    (view J.keep (t.table u)).defect (ray n) 0 ≤
      8*((t.cost u t.L n + t.cost u (t.M 0) n) +
      (t.cost u t.L (n+1) + t.cost u (t.M 0) (n+1))) := by
  rw [cut_defect,retained_edge t u h]
  refine (mul_le_mul_of_nonneg_left (keep_power J _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [reverseEdge,ray_step]
  simp only [power,Cayley.cost]
  rw [norm_sub_rev (u.base t.L (t.w.s (ray (n+1))) - u.base t.L (t.w.s (ray n)))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (four _ _ _ _) (four _ _ _ _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem retained_drift (h : Aligned J.keep t u) (N : ℕ) :
    Band.drift (view J.keep (t.table u)) N ≤
      16 * (Band.loading t u N t.L + Band.loading t u N (t.M 0)) := by
  let c n := t.cost u t.L n + t.cost u (t.M 0) n
  have hn (n : ℕ) : 0 ≤ c n := add_nonneg (t.cost_nonneg _ _ _) (t.cost_nonneg _ _ _)
  have ha : (∑ n ∈ range N, c n) ≤ ∑ n ∈ range (N+1), c n :=
    by rw [sum_range_succ]; exact le_add_of_nonneg_right (hn _)
  have hb : (∑ n ∈ range N, c (n+1)) ≤ ∑ n ∈ range (N+1), c n :=
    by rw [sum_range_succ']; exact le_add_of_nonneg_right (hn _)
  have hc : (∑ n ∈ range (N+1), c n) = Band.loading t u N t.L + Band.loading t u N (t.M 0) :=
    sum_add_distrib
  refine (sum_le_sum (s:=range N) fun n _ => retained_cost J t u h n).trans ?_
  change ∑ n ∈ range N, 8 * (c n + c (n+1)) ≤ _
  rw [← mul_sum,sum_add_distrib]
  linarith only [ha,hb,hc]
end

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

variable (P : Patch l m) {J : Cut (Torus.State μ F)}

theorem patch_aligned (h : One.Readout u A) (ha : Separates J u l m) :
    Aligned J.keep P.turn (pulled P u) := by
  let f p := J.keep (u.velocity l (P.w*p))
  have hf (p q : R) : f (p+q) = f p + f q :=
    by unfold f; rw [mul_add,add_velocity h,map_add]
  let D : R →+ Torus.State μ F := ⟨⟨f, by
    have e := hf 0 0
    rw [add_zero] at e
    exact add_left_cancel ((add_zero _).trans e).symm⟩,hf⟩
  refine ⟨D,fun N hn p => ?_⟩
  rcases hn with rfl | ⟨i,rfl⟩
  · change J.keep ((pulled P u).velocity 1 p) = J.keep (u.velocity l (P.w*(1*p)))
    rw [one_mul,primary_rate]
  · change J.keep ((pulled P u).velocity P.b p) = J.keep (u.velocity l (P.w*(P.b*p)))
    rw [secondary_rate,ha.match_rate _ _ (P.align p)]

theorem retained_total (h : One.Readout u A) (ha : Separates J u l m) (N : ℕ) :
    Band.total (view J.keep (P.probes u)) N ≤
      fixed P u + 8 * Band.fluxSum (view J.keep (P.probes u)) N := by
  let s := view J.keep (P.probes u)
  have hv : ∑ n ∈ range N, Band.V s n ≤ P.K * ‖u.H l u.ψ‖^2 :=
    (sum_le_sum fun _ _ => keep_power J _).trans
      ((Band.back_cost P.turn (pulled P u) N).trans (primary_load P h N))
  have hu : Band.U s 0 ≤ ‖u.hit l P.w‖^2 := (keep_power J _).trans_eq (initial_energy P h)
  have hd : Band.drift s N ≤ 16 * (P.K * ‖u.H l u.ψ‖^2 + P.K * ‖u.H m u.ψ‖^2) :=
    (retained_drift J _ _ (patch_aligned P h ha) N).trans
      (mul_le_mul_of_nonneg_left (add_le_add (primary_load P h N) (secondary_load P h N))
        (by norm_num))
  change Band.total s N ≤ fixed P u + 8 * Band.fluxSum s N
  unfold Band.drift at hd
  simp only [Band.total,Band.supply,Band.fluxSum,sum_add_distrib,← mul_sum,fixed]
  linarith only [hu,hd,hv]

/-- The constants are exactly those for perfect matching, computed
from unprojected outputs at the original three fixed inputs. -/
theorem retained_energy (h : One.Readout u A) (hc : Contact u d l κ)
    (ha : Separates J u l m) (N : ℕ) :
    3 * (strength P d u.ψ.val κ * Band.harmonic N)^2 ≤
      (fixed P u + 8 * Band.fluxSum (view J.keep (P.probes u)) N) * mark P u := by
  let s := view J.keep (P.probes u)
  have hs : Band.Lower s N (strength P d u.ψ.val κ) :=
    fun n _ => ((same_signal J P u ha.tests n).trans (signal P h hc n)).ge
  have hm : ∑ n ∈ range N, Band.M s n ≤ mark P u :=
    (sum_le_sum fun _ _ => keep_power J _).trans (marks P h N)
  exact (Band.finite s (abs_nonneg _) hs).trans
    ((mul_le_mul_of_nonneg_left hm (Band.total_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right (retained_total P h ha N) (mark_nn P u)))

#print axioms retained_total
#print axioms retained_edge
#print axioms retained_cost
#print axioms retained_drift
#print axioms patch_aligned
#print axioms retained_energy

end ADM.LapseShell.Dual.Split
