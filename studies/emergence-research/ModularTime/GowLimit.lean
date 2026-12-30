import ModularTime.GowRecord

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

set_option maxHeartbeats 1800000

abbrev Data := ℝ × ℝ × ℝ × ℝ × ℝ

def rest (x y : ℝ) (z : Data) : ℝ :=
  let h := z.1
  let c := z.2.1
  let d := z.2.2.1
  let u := z.2.2.2.1
  let v := z.2.2.2.2
  h^2*(high x y h-x^8*residualDet (h*x)*(det (h*x)+1)*fit x y h c d) +
    first x y h c d (u*h^6) (v*h^6)*u+second x y h c d (v*h^6)*v

theorem continuous_rest (x y : ℝ) : Continuous (rest x y) := by
  unfold rest high tail fit main rotation first second X Y diff skew
  unfold Q₀ R₀ det J₀ L₀ K₀ A B C D
  unfold residualI residualJ residualK residualL residualQ residualR residualDet
  fun_prop

theorem rest_zero (x y c d : ℝ) : rest x y (0,c,d,0,0)=0 := by simp [rest]

theorem normalize {x y c d p e f : ℝ} (hh : 0 < h)
    (w : det (h*x)^2*p = fit x y h c d + h^8*high x y h +
        first x y h c d e f*e+second x y h c d f*f) :
    ((p-fit x y h c d)/h^6)*det (h*x)^2 = rest x y (h,c,d,e/h^6,f/h^6) := by
  have z := det_error x h
  dsimp only [rest]
  rw [div_mul_cancel₀ _ (by positivity : h^6≠0),div_mul_cancel₀ _ (by positivity : h^6≠0)]
  apply (mul_right_cancel₀ (by positivity : h^6≠0))
  have id (p : ℝ) : p/h^6*h^6=p := div_mul_cancel₀ p (by positivity)
  rw [mul_right_comm, id,add_mul,add_mul,mul_assoc (first _ _ _ _ _ _ _),id,
     mul_assoc (second _ _ _ _ _ _),id]
  linear_combination w - fit x y h c d * z

theorem shrink {u e : ℕ → ℝ} {M : ℝ} (k : Tendsto u atTop (𝓝 0))
    (hp : ∀ n, 0 < u n) (b : ∀ n, |e n| ≤ M*(u n)^7) :
    Tendsto (fun n => e n/(u n)^6) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => M*u n) atTop (𝓝 0) from by simpa using k.const_mul M)
  have p := hp n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < u n ^ 6)]
  exact (div_le_iff₀ (by positivity : 0 < u n ^ 6)).mpr ((b n).trans (by ring_nf;exact le_rfl))

end ModularTime.Gowdy

