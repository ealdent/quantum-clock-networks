import LapseShellTwo

/-! # How much velocity locality is needed for the two fixed lapses?

Only coincidences M p = L q matter. No unit lapse or velocity defined on
all smearings of the pointwise product is required.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}

def L₀ := line.primary
def M₀ := line.pulses.M 0

theorem labels : L₀ = 1 + cs 0 ∧ M₀ = sn 0 := by
  refine ⟨rfl,?_⟩
  change 1 * sn 0 = _
  rw [one_mul]

def Coincide (u : Study R (State μ F)) : Prop :=
  ∀ p q, M₀*p = L₀*q → u.velocity M₀ p = u.velocity L₀ q

theorem Probe.linear (h : Probe line u v) {N : R} (hn : line.pulses.pulse N) :
    ∃ V : R →+ State μ F, ∀ p, u.velocity N p = V p := by
  have h₁ (p q : R) : (⟨u.F (p+q) u.ψ.val,u.keeps (p+q)⟩ : u.D) =
      ⟨u.F p u.ψ.val,u.keeps p⟩ + ⟨u.F q u.ψ.val,u.keeps q⟩ := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h.mark (p+q),h.mark p,h.mark q,
      Lp.coeFn_add (u.F p u.ψ.val) (u.F q u.ψ.val)] with z hpq hp hq he
    change u.F (p+q) u.ψ.val z = (u.F p u.ψ.val + u.F q u.ψ.val) z
    rw [he,Pi.add_apply,hpq,hp,hq,map_add,Complex.ofReal_add,add_smul]
  have h₂ (p q : R) : u.base N (p+q) = u.base N p + u.base N q := by
    apply Lp.ext
    have hb := h.back N hn
    filter_upwards [hb (p+q),hb p,hb q,Lp.coeFn_add (u.base N p) (u.base N q)]
      with z hpq hp hq he
    rw [he,Pi.add_apply,hpq,hp,hq,map_add,Complex.ofReal_add,add_smul]
  have ha (p q : R) : u.velocity N (p+q) = u.velocity N p + u.velocity N q := by
    unfold Study.velocity Study.hit
    rw [h₁,map_add,h₂]
    abel
  exact ⟨⟨⟨u.velocity N,by
    have hh := ha 0 0
    rw [add_zero] at hh
    exact (add_left_cancel ((add_zero _).trans hh)).symm⟩,ha⟩,fun _ => rfl⟩

theorem edge_eq (h : Probe line u v) (hc : Coincide u) (k : Index 1) :
    line.pulses.edge u k 0 =
    (u.base M₀ (line.pulses.w.s k) + u.base M₀ (line.pulses.w.s (next k 0)) -
      (u.base L₀ (line.pulses.w.c k) - u.base L₀ (line.pulses.w.c (next k 0))),
     u.base L₀ (line.pulses.w.s (next k 0)) - u.base L₀ (line.pulses.w.s k) -
      (u.base M₀ (line.pulses.w.c k) + u.base M₀ (line.pulses.w.c (next k 0)))) := by
  obtain ⟨A,hA⟩ := h.linear (N:=M₀) (.inr ⟨0,rfl⟩)
  obtain ⟨B,hB⟩ := h.linear (N:=L₀) (.inl rfl)
  have hL (p : R) : u.hit line.pulses.L p = B p + u.base L₀ p :=
    sub_eq_iff_eq_add.mp (hB p)
  have hM (p : R) : u.hit (line.pulses.M 0) p = A p + u.base M₀ p :=
    sub_eq_iff_eq_add.mp (hA p)
  have he := hc _ _ (line.pulses.sin k 0)
  have hf := hc _ _ (line.pulses.cos k 0)
  rw [hA,hB,map_add,map_sub] at he hf
  have h₁ := eq_sub_iff_add_eq.mp he
  have h₂ := eq_sub_iff_add_eq.mp hf
  apply Prod.ext <;> simp only [Cayley.edge,hM,hL]
  · rw [←h₁]; abel
  · rw [←h₂]; abel

private theorem bound4 {G : Type} [NormedAddCommGroup G] (x y z t : G) :
    ‖x+y-(z-t)‖^2 ≤ 4*(‖x‖^2+‖y‖^2+‖z‖^2+‖t‖^2) := by
  have h : ‖x+y-(z-t)‖ ≤ ‖x‖+‖y‖+‖z‖+‖t‖ := by
    linarith only [norm_sub_le (x+y) (z-t),norm_add_le x y,norm_sub_le z t]
  have hm := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hm,sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖x‖-‖t‖),
    sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖y‖-‖t‖),sq_nonneg (‖z‖-‖t‖)]

theorem edge_sum (h : Probe line u v) (hc : Coincide u) (hd : Backward u v) :
    Summable (fun n => (line.pulses.table u).defect (ray n) 0) := by
  have hs := (cost_summable h (N:=L₀) (.inl rfl) (hd _ (.inl rfl))).add
    (cost_summable h (N:=M₀) (.inr ⟨0,rfl⟩) (hd _ (.inr ⟨0,rfl⟩)))
  refine Summable.of_nonneg_of_le
    (fun n => add_nonneg (power_nonneg _) (power_nonneg _))
    ?_ ((hs.add ((summable_nat_add_iff 1).mpr hs)).mul_left 8)
  intro n
  rw [Cayley.defect_eq,edge_eq h hc,ray_step]
  simp only [power,Cayley.cost]
  rw [norm_sub_rev (u.base L₀ (line.pulses.w.s (ray (n+1))) - u.base L₀ (line.pulses.w.s (ray n)))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (bound4 _ _ _ _) (bound4 _ _ _ _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem exact_pair {κ β : ℝ} {B : Ω → Volume} (hx : u.ψ.val ≠ 0) (h : Probe line u v)
    (ha : ∀ z, 0 < (v z).A L₀)
    (hv : Integrable (fun z => (v z).bound ^ 2 * ρ u.ψ.val z) μ) (hd : Backward u v)
    (hc : ∀ z, Column (m z) (B z))
    (hb : Integrable (fun z => (B z).bound ^ 2 * ρ u.ψ.val z) μ)
    (hκ : κ ≠ 0) (hs : Probe.Law line u v κ) (hl : Coincide u)
    (hh : line.Bracket u v m β) : False := by
  obtain ⟨b,hb',hk⟩ := h.contact hx hκ ha hs
  have hL := cost_summable h (N:=L₀) (.inl rfl) (hd _ (.inl rfl))
  have hV (k : Index 1) : power ((line.pulses.table u).back k) ≤
      ∑' n, line.pulses.cost u L₀ n := by
    rw [eq_ray k]
    exact hL.le_tsum (k 0) (fun i _ => line.pulses.cost_nonneg u L₀ i)
  apply (line.pulses.table u).line_failure (h.mass_zero hv) hk hb' hV (edge_sum h hl hd)
  simp_rw [Cayley.skew_eq]
  exact bracket_series hc hv hb hh

end Face
end Torus
#print axioms Torus.Face.edge_sum
#print axioms Torus.Face.exact_pair
end ADM.LapseShell
