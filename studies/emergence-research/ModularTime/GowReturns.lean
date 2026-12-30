import ModularTime.GowCarrier

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

def phase (x : ℝ) (n : ℕ) : ℝ × ℝ := (cos ((n:ℝ)*x),sin ((n:ℝ)*x))

def Returns (j : ℕ → ℕ) (x : ℝ) :=
  Tendsto (fun n => cos (((j n:ℝ)+1)*x)) atTop (𝓝 1) ∧
  Tendsto (fun n => sin (((j n:ℝ)+1)*x)) atTop (𝓝 0)

theorem difference {x : ℝ} {p : ℝ × ℝ} {g : ℕ → ℕ}
    (u : Tendsto (fun n => phase x (g n)) atTop (𝓝 p))
    {l j : ℕ → ℕ} (m : Tendsto l atTop atTop)
    (eq : ∀ n, (j n:ℝ)+1=(g (l n):ℝ)-(g n:ℝ)) : Returns j x := by
  have f := (continuous_fst.tendsto p).comp u
  have b := (continuous_snd.tendsto p).comp u
  have k : p.1*p.1+p.2*p.2=1 := by
    refine tendsto_nhds_unique ((f.mul f).add (b.mul b)) ?_
    refine tendsto_const_nhds.congr (fun n => ?_)
    simp only [Function.comp_apply,phase,← sq,cos_sq_add_sin_sq]
  constructor
  · have r := ((f.comp m).mul f).add ((b.comp m).mul b)
    rw [k] at r
    refine r.congr (fun n => ?_)
    simp only [Function.comp_apply,phase,eq,sub_mul,cos_sub]
  · have r := ((b.comp m).mul f).sub ((f.comp m).mul b)
    rw [mul_comm p.2,sub_self] at r
    refine r.congr (fun n => ?_)
    simp only [Function.comp_apply,phase,eq,sub_mul,sin_sub]

/-- Common large mode numbers at which both phases return. -/
theorem simultaneous (x y : ℝ) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ Returns j x ∧ Returns j y := by
  let d := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have c : IsCompact d := isCompact_Icc.prod isCompact_Icc
  have h (v : ℝ) (n : ℕ) : phase v n ∈ d :=
    ⟨⟨neg_one_le_cos _,cos_le_one _⟩,neg_one_le_sin _,sin_le_one _⟩
  obtain ⟨p,_,g,hg,e⟩ := (c.prod c).tendsto_subseq
    (x := fun n => (phase x n,phase y n)) (fun n => ⟨h x n,h y n⟩)
  let l := fun n : ℕ => n+1+n
  let j := fun n => g (l n)-g n-1
  have m : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ l n by unfold l; omega) tendsto_id
  have v (n : ℕ) : n+1+g n ≤ g (l n) := hg.add_le_nat _ _
  have a : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ j n by have := v n;unfold j;omega) tendsto_id
  have r (n : ℕ) : (j n:ℝ)+1=(g (l n):ℝ)-(g n:ℝ) := by
    have eq : j n+1+g n=g (l n) := by have := v n;unfold j;omega
    rw [eq_sub_iff_add_eq]
    exact_mod_cast eq
  exact ⟨j,a,difference ((continuous_fst.tendsto p).comp e) m r,
    difference ((continuous_snd.tendsto p).comp e) m r⟩

theorem Returns.shift {j : ℕ → ℕ} {x : ℝ} (u : Returns j x) (m : ℕ) :
    Tendsto (fun n => cos ((((j n+m:ℕ):ℝ)+1)*x)) atTop (𝓝 (cos (m*x))) ∧
    Tendsto (fun n => sin ((((j n+m:ℕ):ℝ)+1)*x)) atTop (𝓝 (sin (m*x))) := by
  have r (n : ℕ) : (((j n+m:ℕ):ℝ)+1)*x=((j n:ℝ)+1)*x+m*x := by
    push_cast
    ring
  have l := (u.1.mul_const (cos (m*x))).sub (u.2.mul_const (sin (m*x)))
  have b := (u.2.mul_const (cos (m*x))).add (u.1.mul_const (sin (m*x)))
  simp only [zero_mul,one_mul,sub_zero,zero_add] at l b
  refine ⟨l.congr (fun n => ?_),b.congr (fun n => ?_)⟩
  · rw [r,cos_add]
  · rw [r,sin_add]

end ModularTime.Gowdy

