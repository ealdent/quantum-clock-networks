import SplitThreeNext

/-! # The cubic Wick symbol one order below the leading momentum response -/

noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ}

def metricAt (x : Raw n) (s : Cell n) (i j : I) :=
  (1/2 : ℝ) * (x (s,(i,j),false) + x (s,(j,i),false))

def firstLower (X P : Tensor ℝ) (i j : I) :=
  (∑ l, X j l * P i l) + ∑ k, X i k * P k j

def firstK (X P : Tensor ℝ) :=
  (∑ i, ∑ j, P i j * firstLower X P i j)
    - (∑ i, P i i) * (∑ i, ∑ j, X i j * P i j)
    + 2 * (∑ i, X i i) * flat P

private def NextAt (x : Raw n) (s : Cell n) (e : E) (r : ℕ) (a b : ℝ) :=
  Next (fun t => read (line x (diagStep n) t) s e) r a b

namespace NextAt
variable {x : Raw n} {s : Cell n} {e g : E} {a b c d : ℝ} {m k : ℕ}

private theorem add (h : NextAt x s e m a b) (l : NextAt x s g m c d) :
    NextAt x s (.add e g) m (a+c) (b+d) := Next.add h l

private theorem sub (h : NextAt x s e m a b) (l : NextAt x s g m c d) :
    NextAt x s (.sub e g) m (a-c) (b-d) := Next.sub h l

private theorem mul (h : NextAt x s e m a b) (l : NextAt x s g k c d) :
    NextAt x s (.mul e g) (m+k+1) (a*c) (a*d+b*c) := Next.mul h l

private theorem total {e : I → E} {a b : I → ℝ}
    (h : ∀ i, NextAt x s (e i) m (a i) (b i)) :
    NextAt x s (.total e) m (∑ i, a i) (∑ i, b i) := by
  simp only [NextAt,read_total]
  exact Next.sum _ (fun i _ => h i)

private theorem halfMul (h : NextAt x s e m a b) :
    NextAt x s (.mul (.coeff (half R)) e) m (1/2*a) (1/2*b) := by
  change Next (fun t => read (line x (diagStep n) t) s (.coeff (half R)) * _) _ _ _
  simp only [read_half]
  exact Next.scale _ h

private theorem p_right (h : NextAt x s e m a b) (i j : I) :
    NextAt x s (.mul e (p i j)) m (a*momentumAt x s i j) (b*momentumAt x s i j) := by
  change Next (fun t => _ * read (line x (diagStep n) t) s (p i j)) _ _ _
  have hp (t : ℝ) : read (line x (diagStep n) t) s (p i j) = momentumAt x s i j := by
    simp [read_p,momentumAt,line,diagStep]
  simp only [hp]
  exact Next.right h _

private theorem p_left (h : NextAt x s e m a b) (i j : I) :
    NextAt x s (.mul (p i j) e) m (momentumAt x s i j*a) (momentumAt x s i j*b) := by
  change Next (fun t => read (line x (diagStep n) t) s (p i j) * _) _ _ _
  have hp (t : ℝ) : read (line x (diagStep n) t) s (p i j) = momentumAt x s i j := by
    simp [read_p,momentumAt,line,diagStep]
  simp only [hp]
  exact Next.scale _ h

end NextAt

private theorem next_q (x : Raw n) (s : Cell n) (i j : I) :
    NextAt x s (q i j) 0 (delta i j) (metricAt x s i j) := by
  have h (i j : I) : NextAt x s (.field ((i,j),false)) 0 (delta i j)
      (x (s,(i,j),false)) := Next.affine _ _
  have l := ((h i j).add (h j i)).halfMul
  rwa [delta_sym j i,show (1/2 : ℝ) * (delta i j + delta i j) = delta i j by ring] at l

private theorem next_delta (x : Raw n) (s : Cell n) :
    NextAt x s deltaE 2 1 (∑ i, metricAt x s i i) := by
  let z := next_q x s
  have h := (((z 0 0).mul (((z 1 1).mul (z 2 2)).sub ((z 1 2).mul (z 2 1)))).sub
    ((z 0 1).mul (((z 1 0).mul (z 2 2)).sub ((z 1 2).mul (z 2 0))))).add
    ((z 0 2).mul (((z 1 0).mul (z 2 1)).sub ((z 1 1).mul (z 2 0))))
  simpa [deltaE,delta,Fin.sum_univ_three,add_comm,add_left_comm,add_assoc] using h

private theorem next_lower (x : Raw n) (s : Cell n) (i j : I) :
    NextAt x s (loweredE i j) 1 (momentumAt x s i j)
      (firstLower (metricAt x s) (momentumAt x s) i j) := by
  have h := NextAt.total fun k => (next_q x s i k).mul (NextAt.total fun l =>
    (next_q x s j l).p_right k l)
  simpa [loweredE,delta,Finset.sum_add_distrib,firstLower] using h

private theorem next_trace (x : Raw n) (s : Cell n) :
    NextAt x s (pairE q p) 0 (∑ i, momentumAt x s i i)
      (∑ i, ∑ j, metricAt x s i j * momentumAt x s i j) := by
  have h := NextAt.total fun i => NextAt.total fun j => (next_q x s i j).p_right i j
  simpa [pairE,delta] using h

private theorem next_kinetic (x : Raw n) (s : Cell n) :
    NextAt x s kinetic 7 (flat (momentumAt x s)) (firstK (metricAt x s) (momentumAt x s)) := by
  have h := NextAt.total fun i => NextAt.total fun j => (next_lower x s i j).p_left i j
  have k := next_trace x s
  have r := ((next_delta x s).mul (next_delta x s)).mul (h.sub (k.mul k).halfMul)
  simp only [one_mul,mul_one] at r
  unfold firstK flat
  convert r using 1
  ring

theorem eval_seven (x : Raw n) (s : Cell n) :
    (jetBlock 7 (expand n kinetic s)).eval x = firstK (metricAt x s) (momentumAt x s) := by
  refine next_jet (a:=flat (momentumAt x s)) ?_
  simp only [eval_expand]
  exact next_kinetic x s

#print axioms metricAt
#print axioms firstLower
#print axioms firstK
#print axioms eval_seven

end ADM.Split.Three
