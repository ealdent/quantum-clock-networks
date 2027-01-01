import LapseShellMixed

/-! # A single real lapse per tested direction

The ratio Mᵢ/L need never be defined. The two identities below hold
even at zeros of L. -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

structure Cayley (d : ℕ) (S : Type) [CommRing S] where
  w : Waves d S
  L : S
  M : Fin d → S
  cos (k : Index d) (i : Fin d) :
    M i * (w.c k + w.c (next k i)) = L * (w.s (next k i) - w.s k)
  sin (k : Index d) (i : Fin d) :
    M i * (w.s k + w.s (next k i)) = L * (w.c k - w.c (next k i))

namespace Cayley
variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CommRing S] {d a : ℕ}

variable (r : Cayley d S) (u : Study S E)

def pulse (N : S) : Prop := N = r.L ∨ ∃ i, N = r.M i

def Local : Prop :=
  ∃ D : S →+ E, ∀ N, r.pulse N → ∀ p, u.velocity N p = D (N*p)

def Bounded (R : ℝ) : Prop :=
  ∀ N, r.pulse N → ∀ k p, Study.Mode r.w k p → ‖u.base N p‖ ≤ R

def form (i : Fin d) (p q : S) :=
  realPair (u.hit r.L p) (u.hit (r.M i) q) - realPair (u.hit (r.M i) p) (u.hit r.L q)

def combined (k : Index d) (i : Fin d) :=
  r.form u i (r.w.s k) (r.w.c k) + r.form u i (r.w.s k) (r.w.c (next k i)) +
  r.form u i (r.w.s (next k i)) (r.w.c k) + r.form u i (r.w.s (next k i)) (r.w.c (next k i))

def edge (k : Index d) (i : Fin d) : Two E :=
  (u.hit (r.M i) (r.w.s k) + u.hit (r.M i) (r.w.s (next k i)) -
    (u.hit r.L (r.w.c k) - u.hit r.L (r.w.c (next k i))),
   u.hit r.L (r.w.s (next k i)) - u.hit r.L (r.w.s k) -
    (u.hit (r.M i) (r.w.c k) + u.hit (r.M i) (r.w.c (next k i))))

def unit (k : Index d) : Two E := (u.hit r.L (r.w.c k),u.hit r.L (r.w.s k))

def table : Array d E where
  mark k := (u.F (r.w.c k) u.ψ.val,u.F (r.w.s k) u.ψ.val)
  unit := r.unit u
  back k := (u.base r.L (r.w.c k),u.base r.L (r.w.s k))
  up k i := r.unit u (next k i) - r.edge u k i
  down k i := r.unit u k + r.edge u k i

theorem defect_eq (k : Index d) (i : Fin d) :
    (r.table u).defect k i = 2 * power (r.edge u k i) := by
  simp only [Array.defect,table,sub_sub_cancel,add_sub_cancel_left,two_mul]

theorem skew_eq (k : Index d) (i : Fin d) :
    (r.table u).skew k i = r.combined u k i := by
  simp only [Array.skew,table,unit,edge,flux,pairing,combined,form,realPair,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,inner_add_left,
    inner_sub_left,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
  have h (p q : S) : (⟪u.hit r.L p,u.hit (r.M i) q⟫_ℂ).re =
      (⟪u.hit (r.M i) q,u.hit r.L p⟫_ℂ).re := flip _ _
  simp only [h]
  ring

theorem contact {Γ : S →+ ℝ}
    (h : ∀ p, realPair (u.velocity r.L p) (u.F p u.ψ.val) = Γ (p*p)) :
    (r.table u).Contact |Γ 1| := by
  intro k
  change _ ≤ |realPair (u.velocity r.L (r.w.c k)) (u.F (r.w.c k) u.ψ.val) +
    realPair (u.velocity r.L (r.w.s k)) (u.F (r.w.s k) u.ψ.val)|
  rw [h,h,←map_add,r.w.circle]

theorem back_bound {R : ℝ} (h : r.Bounded u R) (k : Index d) :
    power ((r.table u).back k) ≤ 64*R^2 := by
  have ht := h _ (.inl rfl) k
  have hc := pow_le_pow_left₀ (norm_nonneg _) (ht _ (.inl rfl)) 2
  have hs := pow_le_pow_left₀ (norm_nonneg _) (ht _ (.inr rfl)) 2
  change ‖u.base r.L (r.w.c k)‖^2 + ‖u.base r.L (r.w.s k)‖^2 ≤ _
  linarith only [hc,hs,sq_nonneg R]

end Cayley
#print axioms Cayley.skew_eq
#print axioms Cayley.contact
end ADM.LapseShell
