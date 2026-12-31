import SplitADMRead

/-! # Exact field homogeneity of the two terms in the ADM polynomial -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace SplitLimit SplitADM
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def Degree (e : E) (d : ℕ) : Prop := ∀ x : Data, ∀ c : ℝ, val (c • x) e = c^d • val x e

namespace Degree
variable {a b : E} {m n : ℕ}

private theorem lit (r : R) : Degree (.coeff r) 0 := by
  intro x c
  rw [pow_zero,one_smul]
  rfl

private theorem rawfield (i : Slot × Bool) : Degree (.field i) 1 := by
  intro x c
  rw [pow_one]
  rfl

private theorem add (ha : Degree a m) (hb : Degree b m) : Degree (.add a b) m := by
  intro x c
  change val (c • x) a + val (c • x) b = c^m • (val x a + val x b)
  rw [ha x c,hb x c,smul_add]

private theorem sub (ha : Degree a m) (hb : Degree b m) : Degree (.sub a b) m := by
  intro x c
  change val (c • x) a - val (c • x) b = c^m • (val x a - val x b)
  rw [ha x c,hb x c,smul_sub]

private theorem mul (ha : Degree a m) (hb : Degree b n) : Degree (.mul a b) (m+n) := by
  intro x c
  change val (c • x) a * val (c • x) b = c^(m+n) • (val x a * val x b)
  rw [ha x c,hb x c,smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]

private theorem step (o : SplitLimit.Op) (ha : Degree a m) : Degree (.step o a) m := by
  intro x c
  change torusModel.act o (val (c • x) a) = c^m • torusModel.act o (val x a)
  rw [ha x c,map_smul]

private theorem total {e : I → E} (h : ∀ i, Degree (e i) m) : Degree (Expr.total e) m := by
  intro x c
  unfold val
  rw [Expr.value_total,Expr.value_total,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => h i x c

private theorem contract {A B : Tensor E} (ha : ∀ i j, Degree (A i j) m)
    (hb : ∀ i j, Degree (B i j) n) : Degree (pairE A B) (m+n) :=
  total fun i => total fun j => (ha i j).mul (hb i j)

private theorem pos (i j : I) : Degree (q i j) 1 :=
  (lit _).mul ((rawfield _).add (rawfield _))
private theorem mom (i j : I) : Degree (p i j) 1 :=
  (lit _).mul ((rawfield _).add (rawfield _))
private theorem deriv (r : Radius) (a i j : I) : Degree (dq r a i j) 1 :=
  (lit _).mul ((step _ (rawfield _)).add (step _ (rawfield _)))
private theorem second (a b i j : I) : Degree (ddq a b i j) 1 :=
  (lit _).mul ((step _ (step _ (rawfield _))).add (step _ (step _ (rawfield _))))

private theorem minor (a b c d : I) :
    Degree (.sub (.mul (q a b) (q c d)) (.mul (q a d) (q c b))) 2 :=
  ((pos _ _).mul (pos _ _)).sub ((pos _ _).mul (pos _ _))

private theorem cofactor (i j : I) : Degree (cofE i j) 2 := by
  fin_cases i <;> fin_cases j <;>
    exact ((pos _ _).mul (pos _ _)).sub ((pos _ _).mul (pos _ _))

private theorem determinant : Degree deltaE 3 :=
  ((pos _ _).mul (minor _ _ _ _)).sub ((pos _ _).mul (minor _ _ _ _)) |>.add
    ((pos _ _).mul (minor _ _ _ _))

private theorem first (r : Radius) (l i j : I) : Degree (firstE r l i j) 1 :=
  (lit _).mul (((deriv _ _ _ _).add (deriv _ _ _ _)).sub (deriv _ _ _ _))

private theorem firstD (a l i j : I) : Degree (firstDE a l i j) 1 :=
  (lit _).mul (((second _ _ _ _).add (second _ _ _ _)).sub (second _ _ _ _))

private theorem connection (r : Radius) (k i j : I) : Degree (gammaE r k i j) 3 :=
  total fun _ => (cofactor _ _).mul (first _ _ _ _)

private theorem connectionD (a k i j : I) : Degree (gammaDE a k i j) 6 :=
  total fun _ => (cofactor _ _).mul
    ((determinant.mul (firstD _ _ _ _)).sub
      (total fun _ => (deriv _ _ _ _).mul (connection _ _ _ _)))

private theorem ric (i j : I) : Degree (ricciE i j) 6 :=
  total fun _ =>
    (((connectionD _ _ _ _).add
      ((total fun _ => connection _ _ _ _).mul (connection _ _ _ _))).sub
      (total fun _ => (connection _ _ _ _).mul (connection _ _ _ _))).sub (connectionD _ _ _ _)

theorem curvature : Degree potential 8 := by
  have hz : Degree (.coeff 0) 8 := by
    intro x c
    change (0:R) = _ • (0:R)
    rw [smul_zero]
  exact hz.sub (contract cofactor ric)

private theorem lower (i j : I) : Degree (loweredE i j) 3 :=
  total fun _ => (pos _ _).mul (total fun _ => (pos _ _).mul (mom _ _))

theorem motion : Degree kinetic 10 :=
  (determinant.mul determinant).mul
    ((contract mom lower).sub ((lit _).mul ((contract pos mom).mul (contract pos mom))))

#print axioms curvature
#print axioms motion
end Degree
end ADM.SplitWick.Domain
