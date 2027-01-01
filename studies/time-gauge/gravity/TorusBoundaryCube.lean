import TorusSignalStencil

/-! # A mixed third derivative controls eight alternating values -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open Filter Set
open AntiWick.Infinite.Signal (third)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


open AntiWick.Infinite.Signal (band)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def square (G : ℝ → ℝ → ℝ) :=
  (G 1 1 - G (-1) 1) - (G 1 (-1) - G (-1) (-1))

def cube (F : ℝ → ℝ → ℝ → ℝ) :=
  square (fun x y => F x y 1) - square (fun x y => F x y (-1))

def affine (b X Y Z : E) (x y z : ℝ) := b + z • Z + y • Y + x • X

private theorem scalar {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F →L[ℝ] G}
    {f' : F →L[ℝ] G} {s : ℝ} (h : HasDerivAt f f' s) (v : F) :
    HasDerivAt (fun t => f t v) (f' v) s := by
  simpa using h.clm_apply (hasDerivAt_const s v)

private theorem mv {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, g t = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope _ _ hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))


theorem cube_mean {H : E → ℝ} (b X Y Z : E)
    (hs : ∀ x y z, band x → band y → band z → ContDiffAt ℝ 3 H (affine b X Y Z x y z)) :
    ∃ x y z, band x ∧ band y ∧ band z ∧ cube (fun i j k => H (affine b X Y Z i j k)) =
      8 * third H (affine b X Y Z x y z) X Y Z := by
  let F := fun x y z : ℝ => H (affine b X Y Z x y z)
  let D := fun x y z : ℝ => fderiv ℝ H (affine b X Y Z x y z) Z
  let J := fun x y z : ℝ => fderiv ℝ (fderiv ℝ H) (affine b X Y Z x y z) Y Z
  have hp : band 1 := by simp [band]
  have hn : band (-1) := by simp [band]
  have hl : (-1:ℝ) < 1 := by norm_num
  have h₁ (x y z : ℝ) (hx : band x) (hy : band y) (hz : band z) :
      HasDerivAt (F x y) (D x y z) z := by
    have he : HasDerivAt (affine b X Y Z x y) Z z := by
      simpa only [one_smul] using ((((hasDerivAt_id' z).smul_const Z).const_add b).add_const
        (y • Y)).add_const (x • X)
    exact ((hs x y z hx hy hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ he
  have h₂ (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun r => square (fun x y => F x y r))
        (square (fun x y => D x y z)) z :=
    ((h₁ 1 1 z hp hp (abs_le.mpr hz)).sub (h₁ (-1) 1 z hn hp (abs_le.mpr hz))).sub
      ((h₁ 1 (-1) z hp hn (abs_le.mpr hz)).sub (h₁ (-1) (-1) z hn hn (abs_le.mpr hz)))
  obtain ⟨z,hz',hz0⟩ := mv hl h₂
  have hz : band z := abs_le.mpr (Ioo_subset_Icc_self hz')
  have h₃ (x y : ℝ) (hx : band x) (hy : band y) :
      HasDerivAt (fun t => D x t z) (J x y z) y := by
    have he : HasDerivAt (fun t => affine b X Y Z x t z) Y y := by
      simpa only [one_smul] using (((hasDerivAt_id' y).smul_const Y).const_add
        (b+z • Z)).add_const (x • X)
    exact scalar ((((hs x y z hx hy hz).fderiv_right (m:=2) le_rfl).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt (f := fun t => affine b X Y Z x t z) y he) Z
  have h₄ (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun t => D 1 t z - D (-1) t z) (J 1 y z - J (-1) y z) y :=
    (h₃ 1 y hp (abs_le.mpr hy)).sub (h₃ (-1) y hn (abs_le.mpr hy))
  obtain ⟨y,hy',hy0⟩ := mv hl h₄
  have hy : band y := abs_le.mpr (Ioo_subset_Icc_self hy')
  have h₅ (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun t => J t y z) (third H (affine b X Y Z x y z) X Y Z) x := by
    have he : HasDerivAt (fun t => affine b X Y Z t y z) X x := by
      simpa only [one_smul] using ((hasDerivAt_id' x).smul_const X).const_add (b+z • Z+y • Y)
    exact scalar (scalar (((((hs x y z (abs_le.mpr hx) hy hz).fderiv_right
      (m:=2) le_rfl).fderiv_right (m:=1) le_rfl).differentiableAt
      le_rfl).hasFDerivAt.comp_hasDerivAt (f := fun t => affine b X Y Z t y z) x he) Y) Z
  obtain ⟨x,hx',hx0⟩ := mv hl h₅
  refine ⟨x,y,z,abs_le.mpr (Ioo_subset_Icc_self hx'),hy,hz,?_⟩
  change cube F = _
  unfold cube square
  unfold square at hz0
  norm_num only [sub_neg_eq_add,one_add_one_eq_two] at hx0 hy0 hz0
  linarith only [hx0,hy0,hz0]

#print axioms cube_mean

end ADM.Quantum.TorusAtlas.Clip.Boundary
