import LapseShellCritical

/-! # The real part of the weak bracket on adjacent real Fourier modes

There are no operator products H(N) H(M) in this file. The products F(p)H(N)ψ
are required only at the fixed lapses in the argument.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

/-- The labels can be an ordinary pointwise algebra of real functions. -/
structure Waves (d : ℕ) (S : Type) [CommRing S] where
  c : Index d → S
  s : Index d → S
  C : Fin d → S
  S₁ : Fin d → S
  add_c (k : Index d) (i : Fin d) : C i * c k - S₁ i * s k = c (next k i)
  add_s (k : Index d) (i : Fin d) : S₁ i * c k + C i * s k = s (next k i)
  sub_c (k : Index d) (i : Fin d) : C i * c (next k i) + S₁ i * s (next k i) = c k
  sub_s (k : Index d) (i : Fin d) : C i * s (next k i) - S₁ i * c (next k i) = s k
  circle (k : Index d) : c k * c k + s k * s k = 1

variable {E S : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CommRing S] {d a : ℕ}

/-- A fixed common test. F may be an unbounded position multiplier.
It can be given arbitrary values on vectors never used in the hypotheses. -/
structure Study (S E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  D : Submodule ℂ E
  ψ : D
  H : S → D →ₗ[ℂ] E
  F : S → E → E
  keeps : ∀ p, F p ψ.val ∈ D

namespace Study
variable (u : Study S E) (w : Waves d S)

def hit (N p : S) : E := u.H N ⟨u.F p u.ψ.val,u.keeps p⟩
def base (N p : S) : E := u.F p (u.H N u.ψ)
def velocity (N p : S) : E := u.hit N p - u.base N p

def form (N p q : S) : ℝ :=
  realPair (u.hit 1 p) (u.hit N q) - realPair (u.hit N p) (u.hit 1 q)

/-- The same two multipliers are used at both ends of an edge. -/
def table : Array d E where
  mark k := (u.F (w.c k) u.ψ.val,u.F (w.s k) u.ψ.val)
  unit k := (u.hit 1 (w.c k),u.hit 1 (w.s k))
  back k := (u.base 1 (w.c k),u.base 1 (w.s k))
  up k i := (u.hit (w.C i) (w.c k) - u.hit (w.S₁ i) (w.s k),
             u.hit (w.S₁ i) (w.c k) + u.hit (w.C i) (w.s k))
  down k i := (u.hit (w.C i) (w.c (next k i)) + u.hit (w.S₁ i) (w.s (next k i)),
               u.hit (w.C i) (w.s (next k i)) - u.hit (w.S₁ i) (w.c (next k i)))

theorem skew_eq (k : Index d) (i : Fin d) :
    (u.table w).skew k i =
    u.form (w.C i) (w.c (next k i)) (w.c k) +
    u.form (w.C i) (w.s (next k i)) (w.s k) +
    u.form (w.S₁ i) (w.s (next k i)) (w.c k) -
    u.form (w.S₁ i) (w.c (next k i)) (w.s k) := by
  simp only [Array.skew,table,flux,pairing,form,realPair,inner_add_right,
    inner_sub_right,inner_add_left,inner_sub_left,Complex.add_re,Complex.sub_re]
  ring

def Pulse (w : Waves d S) (N : S) : Prop :=
  N = 1 ∨ ∃ i : Fin d, N = w.C i ∨ N = w.S₁ i

def Mode (w : Waves d S) (k : Index d) (p : S) : Prop := p = w.c k ∨ p = w.s k

def Local : Prop :=
  ∃ L : S →+ E, ∀ N, Pulse w N → ∀ p, u.velocity N p = L (N * p)

def Bounded (R : ℝ) : Prop :=
  ∀ N, Pulse w N → ∀ k p, Mode w k p → ‖u.base N p‖ ≤ R

def Spatial (b : ℕ) (C : ℝ) : Prop :=
  ∀ k i N, N = w.C i ∨ N = w.S₁ i → ∀ p q, Mode w (next k i) p → Mode w k q →
    |u.form N p q| ≤ C * height k ^ b

theorem spatial_skew {b : ℕ} {C : ℝ} (h : u.Spatial w b C) (k : Index d) (i : Fin d) :
    (u.table w).skew k i ≤ (4*C) * height k ^ b := by
  rw [skew_eq]
  have hc := h k i (w.C i) (.inl rfl)
  have hs := h k i (w.S₁ i) (.inr rfl)
  linarith only [(abs_le.mp (hc _ _ (.inl rfl) (.inl rfl))).2,
    (abs_le.mp (hc _ _ (.inr rfl) (.inr rfl))).2,
    (abs_le.mp (hs _ _ (.inr rfl) (.inl rfl))).2,
    (abs_le.mp (hs _ _ (.inl rfl) (.inr rfl))).1]

end Study
#print axioms Study.skew_eq
#print axioms Study.spatial_skew
end ADM.LapseShell
