import SplitPeakCreate

/-! # Exact lengths of the nonzero terms in both ADM density polynomials -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace SplitADM Finset
open scoped BigOperators
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Count both momentum and metric letters, retaining all stencil multiplicities. -/
private def FixedLength (e : E) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Site n), Fits x (fun l => l.length = d) e

namespace FixedLength
variable {a b : E} {m n : ℕ}

private theorem lit (r : R) : FixedLength (.coeff r) 0 :=
  fun _ _ => Block.on_atom _ rfl

private theorem rawfield (i : Slot × Bool) : FixedLength (.field i) 1 :=
  fun _ _ => Fits.field rfl

private theorem add (ha : FixedLength a m) (hb : FixedLength b m) :
    FixedLength (.add a b) m :=
  fun k x => (ha k x).add (hb k x)

private theorem sub (ha : FixedLength a m) (hb : FixedLength b m) :
    FixedLength (.sub a b) m :=
  fun k x => (ha k x).sub (hb k x)

private theorem mul (ha : FixedLength a m) (hb : FixedLength b n) :
    FixedLength (.mul a b) (m+n) :=
  fun k x => (ha k x).mul (hb k x) fun _ _ hl hr =>
    List.length_append.trans (congrArg₂ (· + ·) hl hr)

private theorem step (o : SplitLimit.Op) (ha : FixedLength a m) :
    FixedLength (.step o a) m := by
  intro k x
  cases o with
  | move u => exact Fits.move u (ha _ _)
  | diff i r b =>
    exact Block.On.scale _
      (Block.On.plus (ha k (x + rot k (arm i r k)))
        (Block.On.scale _ (ha k (x + rot k (-arm i r k)))))
  | edge i b s =>
    exact Block.On.scale _
      (Block.On.plus (ha k (x + rot k (edgeStep k i b))) (Block.On.scale _ (ha k x)))

private theorem total {e : I → E} (h : ∀ i, FixedLength (e i) m) :
    FixedLength (Expr.total e) m :=
  fun k x => Fits.total fun i => h i k x

private theorem contract {A B : Tensor E} (ha : ∀ i j, FixedLength (A i j) m)
    (hb : ∀ i j, FixedLength (B i j) n) : FixedLength (pairE A B) (m+n) :=
  total fun i => total fun j => (ha i j).mul (hb i j)

private theorem pos (i j : I) : FixedLength (q i j) 1 :=
  (lit _).mul ((rawfield _).add (rawfield _))
private theorem deriv (r : Radius) (a i j : I) : FixedLength (dq r a i j) 1 :=
  (lit _).mul ((step _ (rawfield _)).add (step _ (rawfield _)))
private theorem second (a b i j : I) : FixedLength (ddq a b i j) 1 :=
  (lit _).mul ((step _ (step _ (rawfield _))).add (step _ (step _ (rawfield _))))

private theorem minor (a b c d : I) :
    FixedLength (.sub (.mul (q a b) (q c d)) (.mul (q a d) (q c b))) 2 :=
  ((pos _ _).mul (pos _ _)).sub ((pos _ _).mul (pos _ _))

private theorem cofactor (i j : I) : FixedLength (cofE i j) 2 := by
  fin_cases i <;> fin_cases j <;>
    exact ((pos _ _).mul (pos _ _)).sub ((pos _ _).mul (pos _ _))

private theorem determinant : FixedLength deltaE 3 :=
  ((pos _ _).mul (minor _ _ _ _)).sub ((pos _ _).mul (minor _ _ _ _)) |>.add
    ((pos _ _).mul (minor _ _ _ _))

private theorem first (r : Radius) (l i j : I) : FixedLength (firstE r l i j) 1 :=
  (lit _).mul (((deriv _ _ _ _).add (deriv _ _ _ _)).sub (deriv _ _ _ _))

private theorem firstD (a l i j : I) : FixedLength (firstDE a l i j) 1 :=
  (lit _).mul (((second _ _ _ _).add (second _ _ _ _)).sub (second _ _ _ _))

private theorem connection (r : Radius) (k i j : I) : FixedLength (gammaE r k i j) 3 :=
  total fun _ => (cofactor _ _).mul (first _ _ _ _)

private theorem connectionD (a k i j : I) : FixedLength (gammaDE a k i j) 6 :=
  total fun _ => (cofactor _ _).mul
    ((determinant.mul (firstD _ _ _ _)).sub
      (total fun _ => (deriv _ _ _ _).mul (connection _ _ _ _)))

private theorem ric (i j : I) : FixedLength (ricciE i j) 6 :=
  total fun _ =>
    (((connectionD _ _ _ _).add
      ((total fun _ => connection _ _ _ _).mul (connection _ _ _ _))).sub
      (total fun _ => (connection _ _ _ _).mul (connection _ _ _ _))).sub (connectionD _ _ _ _)


private theorem curvature : FixedLength potential 8 := by
  have hz : FixedLength (.coeff 0) 8 := fun _ x => Fits.zero x _
  exact hz.sub (contract cofactor ric)

end FixedLength

theorem potential_length (n : ℕ) (x : Site n) :
    (expand n potential x).On (fun l => l.length = 8) :=
  FixedLength.curvature n x

theorem kinetic_length (n : ℕ) (x : Site n) :
    (expand n kinetic x).On (fun l => l.length = 10) :=
  (Peak.kinetic_support n x).mono fun _ h => h.1

theorem smeared_length {n k : ℕ} {e : E} (f : R)
    (h : ∀ x : Site n, (expand n e x).On (fun l => l.length = k)) :
    (grid n (.mul (.coeff f) e)).On (fun l => l.length = k) := by
  rw [grid]
  refine Block.On.scale _ (Block.on_collect _ fun x _ => ?_)
  exact Fits.coeff_left (p := e) f (h x)

#print axioms potential_length
#print axioms kinetic_length
#print axioms smeared_length

end ADM.Split.Semi
