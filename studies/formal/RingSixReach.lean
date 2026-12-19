import Formal.RingSixBody

/-!
If the optimal score can be approached on a fixed layout, every
positive ordinary level below the reference admits a product Gram
matrix refined by a fixed-size family of exact zero-energy rows.
-/
noncomputable section
namespace RingSix
open RingObservation RingProduct RingGram RingGap RingForest RingAffine
open scoped ComplexConjugate

variable {E S I : Type} [Fintype E] [DecidableEq E] [Fintype S] [Fintype I]
    [DecidableEq I] [Nonempty E] [Nonempty I] [Nonempty S]
    {B : Basis E S I} {R : RingHaar.Ring E} {D : Screen B}

def Near (B : Basis E S I) (R : RingHaar.Ring E) := ∀ ε : ℝ, 0 < ε →
  ∃ (V : Type) (T : History V) (M : V → States E I) (s : V → ℝ) (o : V),
    Trial B R T M s o ∧ loss B M s o < ε

theorem Near.road (n : Near B R) (f : OneChange B) (D : Screen B) :
    Road (leaves B) (interior B) D.q D.gain D.scatter energyAt
      (level E I S) (level E I S/16) := by
  have p : 0 < level E I S := level_pos
  refine ⟨leaves_compact _,interior_compact _,fun _ h => h.1,leaves_nonneg,?_,?_,by positivity,?_⟩
  · intro x hx z
    obtain ⟨v,c,rfl,h⟩ := ideal_row hx z
    exact D.scatter_nn h _
  · intro x hx z _ high
    obtain ⟨v,c,rfl,h⟩ := ideal_row hx z
    exact (D.alternative f h _).resolve_left (fun a => high.ne' a.1)
  intro a b _ pb
  obtain ⟨V,T,M,s,o,u,d⟩ := n ((level E I S/16)/(b+1)) (by positivity)
  refine ⟨V,T,record B M s,o,?_,?_,fair_record u _,end_record u,local_segment u⟩
  · rw [record,u.initial]; exact (D.at_ref _).1
  rw [record,u.initial]
  obtain ⟨_,g,h⟩ := D.at_ref (loss B M s o)
  simp only [tilt,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,g,h]
  change _ < _ - _ - b * loss B M s o
  have q := mul_lt_mul_of_pos_left d (show 0 < b+1 by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at q
  rcases le_total 0 (loss B M s o) with v|v
  · linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos pb v]

omit [DecidableEq I] [Nonempty I] in
theorem ideal_facts (f : OneChange B) {x : Datum E I} (h : x ∈ convexHull ℝ (ideal D)) :
    D.gain x ≤ watt (plain B ∅) x ∧ D.gain x ≤ watt (plain B Finset.univ) x ∧
    ∀ w, ordinary w → watt (D.swap (w,D.ref)) x = D.q x := by
  have low (a : Test E I) (k : ∀ y ∈ ideal D, D.gain y ≤ a y) : D.gain x ≤ a x :=
    sub_nonneg.mp (hull_nonneg (a-D.gain) (fun y m => sub_nonneg.mpr (k y m)) h)
  refine ⟨low _ ?_,low _ ?_,?_⟩
  · intro y m
    obtain ⟨v,c,rfl,p⟩ := ideal_row m.1.1 m.1.2
    exact (D.corners_le f p _).1
  · intro y m
    obtain ⟨v,c,rfl,p⟩ := ideal_row m.1.1 m.1.2
    exact (D.corners_le f p _).2
  intro w reg
  let a := watt (D.swap (w,D.ref))
  have eq (y) (m : y ∈ ideal D) : a y = D.q y := by
    obtain ⟨v,c,rfl,p⟩ := ideal_row m.1.1 m.1.2
    exact D.frozen p m.2 _ reg
  exact le_antisymm (sub_nonneg.mp (hull_nonneg (D.q-a)
    (fun y m => sub_nonneg.mpr (eq y m).le) h)) (sub_nonneg.mp (hull_nonneg (a-D.q)
    (fun y m => sub_nonneg.mpr (eq y m).ge) h))

def phased {k : Type} [CommSemiring k] (u : E → k) (w : Finset E) := ∏ i ∈ w, u i

structure ExactRow (D : Screen B) (v : Local E I ℂ) : Prop where
  desc : ∃ (u : E → ℂ) (c : ℂ), (∀ i, ‖u i‖ = 1) ∧
    ∀ w, ordinary w → phased u w * ray v (plain B w) = c ∧
      ‖ray v (D.swap (w,D.ref))‖^2 = ‖c‖^2

def weighted (i : E) (c : ℂ) (v : Local E I ℂ) : Local E I ℂ :=
  fun j a => weight i c j * v j a

omit [Fintype I] [DecidableEq I] [Nonempty E] [Nonempty S] [Nonempty I] in
theorem bundle_weighted (i : E) (c : ℂ) (v : Local E I ℂ) (x) :
    bundle (weighted i c v) x = c * bundle v x := by
  simp only [bundle,weighted,Finset.prod_mul_distrib,weight_prod]

omit [Fintype I] [DecidableEq I] [Nonempty E] [Nonempty S] [Nonempty I] in
theorem ray_weighted (i : E) (c : ℂ) (v : Local E I ℂ) (x : Port E I S) :
    ray (weighted i c v) x = c * ray v x := by
  simp only [ray,bundle_weighted,Finset.mul_sum]

omit [DecidableEq I] [Nonempty I] in
theorem scaled_row {x : Datum E I} (p : x ∈ ideal D) (a : ℝ) (ha : 0 ≤ a) :
    ∃ v, ExactRow D v ∧ ∀ y z, (a • x.1) y z = conj (bundle v y)*bundle v z := by
  obtain ⟨v,c,rfl,h⟩ := ideal_row p.1.1 p.1.2
  obtain ⟨U,d,m⟩ := h.phase
  let r : ℂ := ↑(Real.sqrt a)
  refine ⟨weighted d r v,⟨correction U d,r*c,correction_norm U d,fun w o => ?_⟩,?_⟩
  · have t := D.frozen h p.2 w o
    rw [D.vol h,watt_pure] at t
    rw [ray_weighted,ray_weighted,mul_left_comm]
    exact ⟨congrArg (r * ·) (m w o),by rw [norm_mul,mul_pow,t,norm_mul,mul_pow]⟩
  intro y z
  change a • stack (RingObservation.rank v) y z = _
  rw [bundle_weighted,bundle_weighted,map_mul,mul_mul_mul_comm,Complex.real_smul]
  have rr : conj r*r = a := by
    rw [star_square,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ha]
  rw [rr]
  simp only [stack,joint,Matrix.of_apply,RingObservation.rank,pure_apply,bundle,Finset.prod_mul_distrib,map_prod]

abbrev Width (E I : Type) [Fintype E] [DecidableEq E] [Fintype I] := Seats (Datum E I)

theorem exact_family (G : E → Mat I) {x : Datum E I} (h : x ∈ convexHull ℝ (ideal D))
    (g : stack (fun i => gram (G i)) = x.1) :
    ∃ t : Width E I → Local E I ℂ, (∀ l i j, ‖t l i j‖ ≤ 1) ∧
      gram (family t * joint G) = gram (joint G) ∧
      ∀ l, ExactRow D (picked (fun i => G i) (t l)) := by
  obtain ⟨v,w,m,p,e⟩ := bounded_hull h
  choose u a b using fun l => scaled_row (m l) (w l) (p.1 l)
  have k : gram (family u) = gram (joint G) := by
    rw [← joint_gram]
    ext y z
    have d := congrArg (fun x : Datum E I => x.1 y z) e
    simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,b] at d
    change _ = stack (fun i => gram (G i)) y z
    rw [g,gram_apply]
    exact d
  obtain ⟨t,c,f⟩ := pull G u k
  refine ⟨t,c,by rw [f,k],fun l => ?_⟩
  have eq (y) : bundle (picked (fun i => G i) (t l)) y = bundle (u l) y := by
    rw [family_mul] at f
    exact congrArg (fun A => A l y) f
  obtain ⟨z,r,n,d⟩ := (a l).desc
  refine ⟨z,r,n,fun i hi => ?_⟩
  have y := d i hi
  simpa only [ray,eq] using y

end RingSix
