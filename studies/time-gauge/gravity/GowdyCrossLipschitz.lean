import GowdyCrossStrip

/-! # Uniform force and tangent bounds away from zero area -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}

def rate (a B : ℝ) := 1/a + 2*B

theorem rate_pos (hl : 0 < l) (hB : 0 ≤ B) : 0 < rate l B := by
  unfold rate
  positivity

private theorem sum_est {a b t : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |-(a+b)/(2*t)| ≤ 1/l * D := by
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  rw [abs_div,abs_neg,abs_of_pos (show 0 < 2*t by linarith)]
  calc
    _ ≤ (D+D)/(2*t) := div_le_div_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add ha hb)) (by linarith)
    _ ≤ (D+D)/(2*l) := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith)
    _ = _ := by ring

private theorem product_est {a b c d : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ D) :
    |a*b+c*d| ≤ 2*B*D := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 2*B*D = D*B+B*D by ring]
  exact add_le_add (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc))

theorem variation_bound {t x : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (hu : ∀ j, |u j (t,x)| ≤ B) (hv : ∀ j, |v j (t,x)| ≤ D) (i : Face) :
    |variation u v i (t,x)| ≤ rate l B * D := by
  unfold variation rate
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add (sum_est hl ht (hv _) (hv _)) ?_)
  split
  · exact product_est (hv _) (hu _) (hu _) (hv _)
  · rw [abs_neg]
    exact product_est (hv _) (hu _) (hu _) (hv _)

private theorem mixed_est {a b c d e f g h t : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (ha : |a-e| ≤ D) (hb : |b-f| ≤ D)
    (hc : |c-g| ≤ D) (hd : |d-h| ≤ D) (hg : |g| ≤ B) (hd' : |d| ≤ B) :
    |(-(a+b)/(2*t)+c*d) - (-(e+f)/(2*t)+g*h)| ≤ rate l B * D := by
  rw [show (-(a+b)/(2*t)+c*d) - (-(e+f)/(2*t)+g*h) =
      -((a-e)+(b-f))/(2*t)+((c-g)*d+g*(d-h)) by ring]
  unfold rate
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (sum_est hl ht ha hb)
    (product_est hc hd' hg hd))

theorem source_lipschitz {t x : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (hu : ∀ j, |u j (t,x)| ≤ B) (hv : ∀ j, |v j (t,x)| ≤ B)
    (hd : ∀ j, |u j (t,x)-v j (t,x)| ≤ D) (i : Face) :
    |source u i (t,x)-source v i (t,x)| ≤ rate l B * D := by
  unfold source force value
  split
  · exact mixed_est hl ht (hd _) (hd _) (hd _) (hd _) (hv _) (hu _)
  · refine mixed_est hl ht (hd _) (hd _) ?_ (hd _) ?_ (hu _)
    · rw [neg_sub_neg,abs_sub_comm]
      exact hd _
    · rw [abs_neg]
      exact hv _

theorem source_bound {t x : ℝ} (hl : 0 < l) (ht : l ≤ t)
    (hu : ∀ j, |u j (t,x)| ≤ B) (i : Face) :
    |source u i (t,x)| ≤ rate l B * B := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (hu i)
  have h : ∀ j, |(0:Bundle) j (t,x)| ≤ B := by simp [hb]
  have hd : ∀ j, |u j (t,x)-(0:Bundle) j (t,x)| ≤ B := by simpa using hu
  have he := source_lipschitz hl ht hu h hd i
  have hh : source (0:Bundle) i (t,x) = 0 := by simp [source,force,value]
  rwa [hh,sub_zero] at he

#print axioms rate_pos
#print axioms variation_bound
#print axioms source_lipschitz
#print axioms source_bound

end ADM.Gowdy.Cross.Char
