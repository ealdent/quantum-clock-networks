import SplitRepeatLine

/-! # Reading the metric trace variation off a lattice stencil -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
variable {n : ℕ}
abbrev Raw (n : ℕ) := SplitLimit.Config n Slot
abbrev Cell (n : ℕ) := Site n

def diagStep (n : ℕ) : Raw n := fun a =>
  if a.2.2 then 0 else delta a.2.1.1 a.2.1.2

def momentumAt (x : Raw n) (s : Cell n) (i j : I) :=
  (1/2 : ℝ) * (x (s,(i,j),true) + x (s,(j,i),true))

def read (x : Raw n) (s : Cell n) (e : E) := e.value (gridModel n) (fields x) s

def Top (x : Raw n) (s : Cell n) (e : E) (d : ℕ) (a : ℝ) :=
  Lead (fun t => read (line x (diagStep n) t) s e) d a

theorem read_total {α : Type} [Fintype α] (x : Raw n) (s : Cell n) (e : α → E) :
    read x s (.total e) = ∑ i, read x s (e i) := by
  simp only [read,Expr.value_total,Finset.sum_apply]

theorem read_diff (x : Raw n) (s : Cell n) (r : Radius) (i : I) (e : E) :
    read x s (.step (.diff i r) e) = (2*r.h n)⁻¹ *
      (read x (s+rot n (arm i r n)) e - read x (s+rot n (-arm i r n)) e) := rfl

theorem read_half (x : Raw n) (s : Cell n) : read x s (.coeff (half R)) = 1/2 := by
  change TorusSpace.eval _ (algebraMap ℝ R _) = _
  rw [AlgHom.commutes]
  rfl

namespace Top
variable {x : Raw n} {s : Cell n} {e g : E} {a b : ℝ} {d r : ℕ}

theorem add (h : Top x s e d a) (k : Top x s g d b) : Top x s (.add e g) d (a+b) :=
  Lead.add h k

theorem sub (h : Top x s e d a) (k : Top x s g d b) : Top x s (.sub e g) d (a-b) :=
  Lead.sub h k

theorem mul (h : Top x s e d a) (k : Top x s g r b) : Top x s (.mul e g) (d+r) (a*b) :=
  Lead.mul h k

theorem halfMul (h : Top x s e d a) : Top x s (.mul (.coeff (half R)) e) d (1/2 * a) := by
  have h0 : Top x s (.coeff (half R)) 0 (1/2) := by
    unfold Top
    simp only [read_half]
    exact Lead.const _
  simpa only [zero_add] using h0.mul h

theorem total {α : Type} [Fintype α] {e : α → E} {a : α → ℝ}
    (h : ∀ i, Top x s (e i) d (a i)) : Top x s (.total e) d (∑ i, a i) := by
  simp only [Top,read_total]
  exact Lead.sum _ (fun i _ => h i)

theorem diff (r : Radius) (i : I) (h : ∀ s, Top x s e d a) :
    Top x s (.step (.diff i r) e) d 0 := by
  unfold Top
  simp only [read_diff]
  simpa only [sub_self,mul_zero] using Lead.scale ((2*r.h n)⁻¹)
    (Lead.sub (h (s+rot n (arm i r n))) (h (s+rot n (-arm i r n))))

end Top

#print axioms read_total
#print axioms read_diff
#print axioms read_half
#print axioms Top.add
#print axioms Top.sub
#print axioms Top.mul
#print axioms Top.halfMul
#print axioms Top.total
#print axioms Top.diff

end ADM.Split.Repeat
