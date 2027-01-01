import LapseShellMaximum
import LapseShellFew

/-! # The two-lapse edge error is ℓ² if the backward products are ℓ² -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

namespace Cayley
variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CommRing S] {d a : ℕ}

variable (r : Cayley 1 S) (u : Study S E)

def cost (N : S) (n : ℕ) :=
  ‖u.base N (r.w.c (ray n))‖^2 + ‖u.base N (r.w.s (ray n))‖^2

theorem cost_nonneg (N : S) (n : ℕ) : 0 ≤ r.cost u N n := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem edge_eq (hl : r.Local u) (k : Index 1) :
    r.edge u k 0 =
    (u.base (r.M 0) (r.w.s k) + u.base (r.M 0) (r.w.s (next k 0)) -
      (u.base r.L (r.w.c k) - u.base r.L (r.w.c (next k 0))),
     u.base r.L (r.w.s (next k 0)) - u.base r.L (r.w.s k) -
      (u.base (r.M 0) (r.w.c k) + u.base (r.M 0) (r.w.c (next k 0)))) := by
  obtain ⟨D,hD⟩ := hl
  have hL (p : S) : u.hit r.L p = D (r.L*p) + u.base r.L p :=
    sub_eq_iff_eq_add.mp (hD _ (.inl rfl) p)
  have hM (p : S) : u.hit (r.M 0) p = D (r.M 0*p) + u.base (r.M 0) p :=
    sub_eq_iff_eq_add.mp (hD _ (.inr ⟨0,rfl⟩) p)
  have he := congrArg D (r.sin k 0)
  have hf := congrArg D (r.cos k 0)
  rw [mul_add,mul_sub,map_add,map_sub] at he hf
  have h₁ := eq_sub_iff_add_eq.mp he
  have h₂ := eq_sub_iff_add_eq.mp hf
  apply Prod.ext <;> simp only [edge,hM,hL]
  · rw [←h₁]; abel
  · rw [←h₂]; abel

omit [InnerProductSpace ℂ E] in
private theorem four (x y z t : E) :
    ‖x+y-(z-t)‖^2 ≤ 4*(‖x‖^2+‖y‖^2+‖z‖^2+‖t‖^2) := by
  have h : ‖x+y-(z-t)‖ ≤ ‖x‖+‖y‖+‖z‖+‖t‖ := by
    linarith only [norm_sub_le (x+y) (z-t),norm_add_le x y,norm_sub_le z t]
  have hm := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hm,sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖x‖-‖t‖),
    sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖y‖-‖t‖),sq_nonneg (‖z‖-‖t‖)]

theorem edge_le (hl : r.Local u) (n : ℕ) :
    (r.table u).defect (ray n) 0 ≤ 8*((r.cost u r.L n + r.cost u (r.M 0) n) +
      (r.cost u r.L (n+1) + r.cost u (r.M 0) (n+1))) := by
  rw [defect_eq,edge_eq _ _ hl,ray_step]
  simp only [power,cost]
  rw [norm_sub_rev (u.base r.L (r.w.s (ray (n+1))) - u.base r.L (r.w.s (ray n)))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (four _ _ _ _) (four _ _ _ _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem edge_sum (hl : r.Local u) (hL : Summable (r.cost u r.L))
    (hM : Summable (r.cost u (r.M 0))) :
    Summable (fun n => (r.table u).defect (ray n) 0) := by
  have ha := hL.add hM
  exact Summable.of_nonneg_of_le
    (fun n => add_nonneg (power_nonneg _) (power_nonneg _))
    (r.edge_le u hl) ((ha.add ((summable_nat_add_iff 1).mpr ha)).mul_left 8)

theorem divergent (hl : r.Local u) (hL : Summable (r.cost u r.L))
    (hM : Summable (r.cost u (r.M 0))) (hm : (r.table u).Mass 0)
    {b : ℝ} (hb : 0 < b) (hk : (r.table u).Contact b) :
    ¬ Summable (fun n => |r.combined u (ray n) 0| / ((n:ℝ)+1)) := by
  have hV (k : Index 1) : power ((r.table u).back k) ≤ ∑' n, r.cost u r.L n := by
    rw [eq_ray k]
    exact hL.le_tsum (k 0) (fun i _ => r.cost_nonneg u r.L i)
  simpa only [skew_eq] using
    (r.table u).line_failure hm hk hb hV (r.edge_sum u hl hL hM)

end Cayley
#print axioms Cayley.edge_le
#print axioms Cayley.divergent
end ADM.LapseShell
