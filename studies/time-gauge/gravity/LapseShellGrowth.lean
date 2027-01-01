import LapseShellPair

/-! # Telescoping with a critical error allowance

The squared velocity error may grow like height^(d+a-2), the
bracket like height^(d+a-1). Here a measures extra square summability
of the position coefficients. The unweighted case is a = 0.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

private theorem gain (h : ℝ) (hh : 1 ≤ h) {m : ℕ} (hm : 0 < m) :
    (4*h+2)*h^m ≤ (4*h-1)*(h+1)^m := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ n =>
    rw [pow_succ,pow_succ]
    have hp : 0 ≤ h := by linarith
    have hu := pow_le_pow_left₀ hp (show h ≤ h+1 by linarith) n
    calc
      _ = ((4*h+2)*h)*h^n := by ring
      _ ≤ ((4*h-1)*(h+1))*(h+1)^n :=
        mul_le_mul (by linarith) hu (by positivity)
          (mul_nonneg (by linarith) (by positivity))
      _ = _ := by ring

theorem transfer {h A C x y : ℝ} (hh : 1 ≤ h) {m : ℕ} (hm : 0 < m)
    (hc : 0 ≤ C) (ha : 8*A ≤ C) (hx : x ≤ C*h^m)
    (hy : 4*h*(y-x) ≤ 4*A*h^m + (y+x) + 4*A*h^m) :
    y ≤ C*(h+1)^m := by
  have hp : 0 < h := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 4*h-1 by linarith)
  have ht := mul_le_mul_of_nonneg_left (gain h hh hm) hc
  have ht' := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4*h+1 by positivity)
  have hh' := mul_le_mul_of_nonneg_right ha (show 0 ≤ h^m by positivity)
  linarith only [hy,ht,ht',hh']

/-- An array of vectors, all on the same state. mark = F(k)ψ,
unit = H(1)F(k)ψ, back = F(k)H(1)ψ. The two edge vectors are
combinations of four other normal outputs (see LapseShellForm). -/
structure Array (d : ℕ) (E : Type) where
  mark : Index d → Two E
  unit : Index d → Two E
  back : Index d → Two E
  up : Index d → Fin d → Two E
  down : Index d → Fin d → Two E

namespace Array
variable {E : Type} [NormedAddCommGroup E] {d a : ℕ} (s : Array d E)

def defect (k : Index d) (i : Fin d) :=
  power (s.unit (next k i) - s.up k i) + power (s.down k i - s.unit k)

def Drift (m : ℕ) (A : ℝ) := ∀ k i,
  height k ^ 2 * s.defect k i ≤ A * height k ^ m

def Mass (a : ℕ) := Summable fun k => height k ^ a * power (s.mark k)

variable [InnerProductSpace ℂ E]

def skew (k : Index d) (i : Fin d) :=
  flux (s.unit (next k i)) (s.unit k) (s.up k i) (s.down k i)

def Small (m : ℕ) (A : ℝ) := ∀ k i,
  height k * s.skew k i ≤ A * height k ^ m

def Contact (b : ℝ) :=
  ∀ k, b ≤ |pairing (s.unit k - s.back k) (s.mark k)|

variable {m : ℕ} {A C b : ℝ}

theorem grow (hm : 0 < m) (hc : 0 ≤ C) (ha : 8*A ≤ C) (hz : power (s.unit 0) ≤ C)
    (hd : s.Drift m A) (hs : s.Small m A) (k : Index d) :
    power (s.unit k) ≤ C * height k ^ m := by
  refine extend (p:=fun l => power (s.unit l) ≤ C * height l ^ m) ?_ ?_ k
  · simpa only [height,rank,Pi.zero_apply,Finset.sum_const_zero,
      Nat.cast_zero,zero_add,one_pow,mul_one] using hz
  intro l ih i
  rw [height_next]
  refine transfer (height_one l) hm hc ha ih ?_
  have ht := flux_bound (s.unit (next l i)) (s.unit l) (s.up l i) (s.down l i) (height l)
  have h₁ := hd l i
  have h₂ := hs l i
  unfold skew at h₂
  unfold defect at h₁
  linarith only [ht,h₁,h₂]

theorem lower (hc : s.Contact b) (hb : 0 < b)
    {k : Index d} {R : ℝ} (hu : power (s.unit k) ≤ R)
    (hV : power (s.back k) ≤ R) :
    b^2 ≤ 4 * R * power (s.mark k) := by
  have hh := pow_le_pow_left₀ hb.le (hc k) 2
  rw [sq_abs] at hh
  refine (hh.trans (pair_sq _ _)).trans (mul_le_mul_of_nonneg_right ?_ (power_nonneg _))
  linarith only [hu,hV,power_sub (s.unit k) (s.back k)]

theorem obstruction (hd : 0 < d) (hm : s.Mass a) (hb : 0 < b) (hk : s.Contact b)
    (hV : ∀ k, power (s.back k) ≤ A * height k^(d+a))
    (hδ : s.Drift (d+a) A) (hs : s.Small (d+a) A) : False := by
  let C := power (s.unit 0) + 8*|A| + 1
  have hz := power_nonneg (s.unit 0)
  have hp := le_abs_self A
  have hc : 0 < C := by unfold C; positivity
  have hU := s.grow (m:=d+a) (by omega) hc.le (A:=A)
    (by unfold C; linarith only [hz,hp]) (by unfold C; linarith [abs_nonneg A]) hδ hs
  apply critical hd (c:=b^2/(4*C)) (by positivity)
    (fun k => mul_nonneg (pow_nonneg (height_pos k).le a) (power_nonneg (s.mark k))) _ hm
  intro k
  have hG : power (s.back k) ≤ C * height k^(d+a) :=
    (hV k).trans (mul_le_mul_of_nonneg_right
      (show A ≤ C by unfold C; linarith [abs_nonneg A]) (pow_nonneg (height_pos k).le _))
  have hh := s.lower hk hb (hU k) hG
  rw [div_le_iff₀ (by positivity)]
  rw [pow_add] at hh
  linarith only [hh]

end Array
#print axioms transfer
#print axioms Array.grow
#print axioms Array.obstruction
end ADM.LapseShell
