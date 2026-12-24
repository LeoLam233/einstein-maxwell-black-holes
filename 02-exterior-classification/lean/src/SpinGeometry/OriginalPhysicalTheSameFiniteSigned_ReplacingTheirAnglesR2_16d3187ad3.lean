import integration_tod3.SpinActualTheOriginalFiniteCompactFaceCollarsConstructOneBoundaryHeightWithNoExtraGlobalFunction
import integration_tod3.SpinActualEveryOriginalCompactBoundaryProductProducesItsGenuineSignedCrossingChartOnTheConstructedDouble
import integration_tod3.SpinActualTheOriginalSphericalBoundaryProductsAutomaticallySupplyAllPhysicalSpinCrossingInputsOnTheSameSelectedDouble

/-! The small closed-sphere collars used by the actual double have
normal clock b, not the old unscaled boundary coordinate. Shrink
each original collar to its real radius r<a so b=r/(2a) identically.
The new product is literally the same angular point and exactly
that rescaled original radius, including its true physical face. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12400000

variable {S Ω : Type*} [TopologicalSpace S] [TopologicalSpace Ω]

def actualSpinTrueSmallerOriginalBoundaryRoom
    (U : Set S) (L a : ℝ) (C : U ≃ₜ Ω×Ico (0:ℝ) L) : Set S :=
  Subtype.val '' {y : U | (C y).2.val<a}

theorem actual_spin_the_true_smaller_original_boundary_room_is_open_and_has_only_points_of_the_same_old_collar
    (U : Set S) (uo : IsOpen U) (L a : ℝ) (C : U ≃ₜ Ω×Ico (0:ℝ) L) :
    IsOpen (actualSpinTrueSmallerOriginalBoundaryRoom U L a C) ∧
      actualSpinTrueSmallerOriginalBoundaryRoom U L a C⊆U := by
  have r : Continuous (fun y : U=>(C y).2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp C.continuous)
  exact ⟨uo.isOpenMap_subtype_val _ (isOpen_lt r continuous_const),fun _ ⟨y,_,e⟩=>e ▸ y.property⟩

def actualSpinTheSameRescaledOriginalBoundaryProduct
    (U : Set S) (L a : ℝ) (ap : 0<a) (aL : a<L) (C : U ≃ₜ Ω×Ico (0:ℝ) L) :
    actualSpinTrueSmallerOriginalBoundaryRoom U L a C ≃ₜ Ω×Ico (0:ℝ) (1/2) := by
  let V := actualSpinTrueSmallerOriginalBoundaryRoom U L a C
  have cut (y : V) : ∃ q : U,(C q).2.val<a ∧ q.val=y.val := y.property
  let ι : V→U := fun y=>⟨y.val,by obtain ⟨q,_,e⟩ := cut y; exact e ▸ q.property⟩
  have qr (y : V) : (C (ι y)).2.val<a := by
    obtain ⟨q,qC,eq⟩ := cut y
    exact (Subtype.ext eq : q=ι y) ▸ qC
  have p2 : 0<2*a := mul_pos (by norm_num) ap
  have cutr (t : Ico (0:ℝ) L) (h : t.val<a) : t.val/(2*a)∈Ico (0:ℝ) (1/2) := by
    refine ⟨div_nonneg t.property.1 p2.le,(div_lt_iff₀ p2).2 ?_⟩
    linarith only [h]
  let F : V→Ω×Ico (0:ℝ) (1/2) := fun y=>
    ((C (ι y)).1,⟨(C (ι y)).2.val/(2*a),cutr (C (ι y)).2 (qr y)⟩)
  have rlt (t : Ico (0:ℝ) (1/2)) : 2*a*t.val<a := by
    have h := mul_lt_mul_of_pos_left t.property.2 p2
    linarith only [h]
  let R : Ω×Ico (0:ℝ) (1/2)→Ω×Ico (0:ℝ) L := fun y=>
    (y.1,⟨2*a*y.2.val,mul_nonneg p2.le y.2.property.1,(rlt y.2).trans aL⟩)
  let G : Ω×Ico (0:ℝ) (1/2)→V := fun y=>
    ⟨(C.symm (R y)).val,⟨C.symm (R y),by
      change (C (C.symm (R y))).2.val<a
      rw [C.apply_symm_apply]
      exact rlt y.2,rfl⟩⟩
  have Gι (y : Ω×Ico (0:ℝ) (1/2)) : ι (G y)=C.symm (R y) := Subtype.ext rfl
  have RT (y : V) : R (F y)=C (ι y) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change 2*a*((C (ι y)).2.val/(2*a))=(C (ι y)).2.val
    rw [mul_comm,div_mul_cancel₀ _ p2.ne']
  have l (y : V) : G (F y)=y := by
    apply Subtype.ext
    change (C.symm (R (F y))).val=y.val
    rw [RT]
    exact congrArg Subtype.val (C.symm_apply_apply (ι y))
  have r (y : Ω×Ico (0:ℝ) (1/2)) : F (G y)=y := by
    change ((C (ι (G y))).1,⟨(C (ι (G y))).2.val/(2*a),_⟩)=y
    have z : C (ι (G y))=R y := (congrArg C (Gι y)).trans (C.apply_symm_apply (R y))
    have za : (C (ι (G y))).1=y.1 := by
      rw [z]
    refine Prod.ext za (Subtype.ext ?_)
    change (C (ι (G y))).2.val/(2*a)=y.2.val
    rw [z]
    change (2*a*y.2.val)/(2*a)=y.2.val
    rw [mul_comm, mul_div_cancel_right₀ _ p2.ne']
  have ιc : Continuous ι := continuous_subtype_val.subtype_mk _
  have FC : Continuous F := (continuous_fst.comp (C.continuous.comp ιc)).prodMk
    (((continuous_subtype_val.comp (continuous_snd.comp (C.continuous.comp ιc))).div_const _).subtype_mk _)
  have RC : Continuous R := continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have GC : Continuous G := (continuous_subtype_val.comp (C.symm.continuous.comp RC)).subtype_mk _
  exact ⟨⟨F,G,l,r⟩,FC,GC⟩

theorem actual_spin_the_smaller_boundary_product_uses_the_original_angle_and_the_exact_normalization_of_the_very_same_old_cut
    (U : Set S) (L a : ℝ) (ap : 0<a) (aL : a<L) (C : U ≃ₜ Ω×Ico (0:ℝ) L)
    (x : actualSpinTrueSmallerOriginalBoundaryRoom U L a C) (h : x.val∈U) :
    let J := actualSpinTheSameRescaledOriginalBoundaryProduct U L a ap aL C
    (J x).1=(C ⟨x.val,h⟩).1 ∧ (J x).2.val=(C ⟨x.val,h⟩).2.val/(2*a) :=
  ⟨rfl,rfl⟩

theorem actual_spin_the_true_smaller_original_cut_products_have_exactly_the_height_of_the_same_constructed_double
    [T2Space S] [CompactSpace Ω] {I : Type*} [Fintype I]
    (U : I→Set S) (uo : ∀ i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀ i,0<a i) (small : ∀ i,2*a i<L i)
    (C : ∀ i,U i ≃ₜ Ω×Ico (0:ℝ) (L i)) (sep : Pairwise (fun i j=>Disjoint (U i) (U j))) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a C
    let V := fun i=>actualSpinTrueSmallerOriginalBoundaryRoom (U i) (L i) (a i) (C i)
    (∀ i,IsOpen (V i)) ∧ {x : S | b x=0}⊆⋃ i,V i ∧
      ∃ J : ∀ i,V i ≃ₜ Ω×Ico (0:ℝ) (1/2),
        (∀ i x,(J i x).2.val=b x.val) ∧
        (∀ i (x : V i) (h : x.val∈U i),(J i x).1=(C i ⟨x.val,h⟩).1) ∧
        Pairwise (fun i j=>Disjoint (V i) (V j)) := by
  intro b V
  have aL (i : I) : a i<L i := by linarith only [small i,ap i]
  let J := fun i=>actualSpinTheSameRescaledOriginalBoundaryProduct (U i) (L i) (a i) (ap i) (aL i) (C i)
  have Q (i : I) := actual_spin_the_true_smaller_original_boundary_room_is_open_and_has_only_points_of_the_same_old_collar
    (U i) (uo i) (L i) (a i) (C i)
  have B := actual_spin_the_finitely_many_original_disjoint_compact_faces_pay_one_global_signed_double_with_their_exact_boundary_and_normal_scale
    U uo L a ap small C sep
  refine ⟨fun i=>(Q i).1,?_,J,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,h,z⟩ := (B.2.2.2.1 x).mp hx
    refine mem_iUnion.mpr ⟨i,⟨⟨x,h⟩,?_,rfl⟩⟩
    change (C i ⟨x,h⟩).2.val<a i
    simpa only [z] using ap i
  · intro i x
    obtain ⟨q,h,e⟩ := x.property
    have xU : x.val∈U i := e ▸ q.property
    have eq : (⟨x.val,xU⟩ : U i)=q := Subtype.ext e.symm
    have hsmall : (C i ⟨x.val,xU⟩).2.val≤a i := by
      rw [eq]
      exact h.le
    have cb := B.2.2.2.2 i x.val xU hsmall
    exact (actual_spin_the_smaller_boundary_product_uses_the_original_angle_and_the_exact_normalization_of_the_very_same_old_cut
      (U i) (L i) (a i) (ap i) (aL i) (C i) x xU).2.trans cb.symm
  · intro i x h
    exact (actual_spin_the_smaller_boundary_product_uses_the_original_angle_and_the_exact_normalization_of_the_very_same_old_cut
      (U i) (L i) (a i) (ap i) (aL i) (C i) x h).1
  · intro i j IJ
    exact (sep IJ).mono (Q i).2 (Q j).2

/-- The normalized reflecting rooms are constructed from the original finite
physical collar products used to define the double's own height. Their angular
coordinate is the original angle, not a separately chosen seam chart. -/
theorem actual_spin_the_one_original_finite_spherical_collar_roster_constructs_its_true_reflecting_room_family_and_retains_each_original_angle
    [T2Space S] {I : Type*} [Fintype I]
    (U : I→Set S) (uo : ∀i,IsOpen (U i)) (L a : I→ℝ) (ap : ∀i,0<a i)
    (small : ∀i,2*a i<L i)
    (C : ∀i,U i≃ₜActualEndUnitSphere×Ico (0:ℝ) (L i))
    (sep : Pairwise (fun i j=>Disjoint (U i) (U j))) :
    let b := actualSpinOriginalFiniteCompactBoundaryHeight U L a C
    ∃ W : ActualSpinDisjointOriginalSphericalBoundaryProducts b I,
      (∀i,W.room i=actualSpinTrueSmallerOriginalBoundaryRoom (U i) (L i) (a i) (C i)) ∧
      (∀i,W.height i=(1/2:ℝ)) ∧
      ∀ i (x : W.room i) (h : x.val∈U i),(W.product i x).1=(C i ⟨x.val,h⟩).1 := by
  intro b
  letI : CompactSpace ActualEndUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceModel) (1:ℝ))
  obtain ⟨op,cover,J,jr,angle,disj⟩ :=
    actual_spin_the_true_smaller_original_cut_products_have_exactly_the_height_of_the_same_constructed_double
      U uo L a ap small C sep
  let W : ActualSpinDisjointOriginalSphericalBoundaryProducts b I := {
    room := fun i=>actualSpinTrueSmallerOriginalBoundaryRoom (U i) (L i) (a i) (C i)
    openRoom := op
    height := fun _=>1/2
    heightPositive := fun _=>by norm_num
    product := J
    sameOriginalHeight := jr
    disjointRoom := disj
    coversBoundary := fun x hx=>mem_iUnion.mp (cover hx) }
  exact ⟨W,fun _=>rfl,fun _=>rfl,angle⟩

#print axioms actual_spin_the_one_original_finite_spherical_collar_roster_constructs_its_true_reflecting_room_family_and_retains_each_original_angle
#print axioms actualSpinTheSameRescaledOriginalBoundaryProduct
#print axioms actual_spin_the_smaller_boundary_product_uses_the_original_angle_and_the_exact_normalization_of_the_very_same_old_cut
#print axioms actual_spin_the_true_smaller_original_cut_products_have_exactly_the_height_of_the_same_constructed_double
end
end EMClassification.Tod3.SpinEnd
