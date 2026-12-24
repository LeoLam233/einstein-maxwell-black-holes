import C30RSeatSpin.OriginalPhysicalActualSimplyConnectedCompactCutItselfHasZeroRelativeSecondHomology

/-! C30R L2479–2483, without assuming the boundary has already been
recognized as spherical. The original boundary moves continuously
to one genuine exterior height of each of its old collars, with
exactly the same angle. The unchanged original collar clamp sends
that exterior back and is a left inverse there. Actual relative
second vanishing in the original orbit carrier then fills every
boundary one-cycle on its own real boundary. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology CategoryTheory Limits
open scoped Topology
noncomputable section
set_option autoImplicit false

open Lean in
macro "originalCutExteriorBoundaryProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalTruncatedCoreBoundarySphereChainDecomposition 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CompactSpace Y]

private theorem genuineNativeOneChainsPushComposite
    {U V W : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    (g : C(V,W)) (f : C(U,V)) (z : NativeChain U 1) :
    nativeChainPush g 1 (nativeChainPush f 1 z)=nativeChainPush (g.comp f) 1 z := by
  have h : (nativeChainPush g 1).comp (nativeChainPush f 1)=nativeChainPush (g.comp f) 1 := by
    apply Finsupp.lhom_ext
    intro p a
    have e : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [e,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h z

private theorem genuineNativeOneChainIdentity
    {U : Type*} [TopologicalSpace U] (z : NativeChain U 1) :
    nativeChainPush (ContinuousMap.id U) 1 z=z := by
  have h : nativeChainPush (ContinuousMap.id U) 1=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p a
    have e : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [e,map_smul,map_smul]
    congr 1
    simp only [nativeChainPush_on_generator,ContinuousMap.id_comp,LinearMap.id_apply]
  exact LinearMap.congr_fun h z

theorem the_actual_boundary_cycle_bounds_on_its_own_boundary_from_the_real_exterior_section_and_original_ambient_relative_second_vanishing
    [SimplyConnectedSpace X]
    (A : Set X) (B : Set A)
    (exterior : OriginalActualRelativeDegreeAllBound Aᶜ 1)
    (i : C(B,X)) (r : C(X,A))
    (out : ∀x : B,i x∈Aᶜ)
    (home : MapsTo r Aᶜ B) (back : ∀x : B,r (i x)=x.val)
    (z : NativeChain B 1) (zc : nativeDel1 B z=0) :
    ∃ w : NativeChain B 2,nativeDel2 B w=z := by
  let D := Aᶜ
  let j : C(D,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let i₀ : C(B,D) := ⟨fun x=>⟨i x,out x⟩,i.continuous.subtype_mk _⟩
  let r₀ : C(D,B) := ⟨fun x=>⟨r x.val,home x.property⟩,(r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have into : j.comp i₀=i := by apply ContinuousMap.ext; intro x; rfl
  have left : r₀.comp i₀=ContinuousMap.id B := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (back x)
  let s := nativeChainPush i 1 z
  have closed : nativeDel1 X s=0 := by
    change nativeDel1 X (nativeChainPush i 1 z)=0
    rw [original_true_one_boundary_pays_its_same_actual_two_endpoint_push,zc,map_zero]
  obtain ⟨u,hu⟩:=native_mod_two_one_cycles_bound s closed
  have uc : originalActualRelativeDegreeCycle D 1 u := by
    change originalStandardDegreeBoundary X 1 u∈originalChainIn D 1
    rw [original_standard_degree_boundary_two_is_the_same_native_boundary,hu]
    refine ⟨nativeChainPush i₀ 1 z,?_⟩
    change nativeChainPush j 1 (nativeChainPush i₀ 1 z)=nativeChainPush i 1 z
    rw [genuineNativeOneChainsPushComposite,into]
  obtain ⟨a,ua⟩:=exterior u uc
  obtain ⟨v,uv⟩:=ua
  change nativeChainPush j 2 v=u+originalStandardDegreeBoundary X 2 a at uv
  rw [original_standard_degree_boundary_three_is_the_same_native_boundary] at uv
  have proofV : nativeDel2 D v=nativeChainPush i₀ 1 z := by
    apply nativeChainPush_injective j Subtype.val_injective 1
    rw [←nativeDel2_push,uv,map_add,hu,nativeDel2_del3,add_zero,genuineNativeOneChainsPushComposite,into]
  refine ⟨nativeChainPush r₀ 2 v,?_⟩
  rw [nativeDel2_push,proofV,genuineNativeOneChainsPushComposite,left,genuineNativeOneChainIdentity]

variable (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
variable (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)

local notation "K" => (Set.Elem (actualCollarTruncationCore C b J))
local notation "B" => (Set.Elem (nativeActualCoreBoundary C b J))

include hb sep in
theorem the_same_real_boundary_of_the_original_finite_cut_has_one_continuous_exterior_read_at_the_same_angle_and_the_original_clamp_returns_it_exactly :
    ∃ (r : C(X,K)) (u : C(B,X)),
      (∀x : B,u x∈(actualCollarTruncationCore C b J)ᶜ) ∧
      MapsTo r (actualCollarTruncationCore C b J)ᶜ (nativeActualCoreBoundary C b J) ∧
      ∀ x : B,r (u x)=x.val := by
  classical
  obtain ⟨r,rr,_,_⟩:=
    actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point C b hb sep J
  let P : J→Set B := (originalCutExteriorBoundaryProof% boundaryPatch) C b J
  let i (x : B) : J := Classical.choose ((originalCutExteriorBoundaryProof% boundaryPatch_cover) C b hb sep J x)
  have owns (x : B) : x∈P (i x) := Classical.choose_spec ((originalCutExteriorBoundaryProof% boundaryPatch_cover) C b hb sep J x)
  have Pa (j : J) : IsOpen (P j) := (originalCutExteriorBoundaryProof% boundaryPatch_open) C b J j
  have above (j : J) : (C j.val).lower<b j.val+1 :=
    (hb j.val).trans (lt_add_of_pos_right _ zero_lt_one)
  let o (j : J) (x : B) (hx : x∈P j) : X :=
    ((C j.val).coordinates.symm (((C j.val).coordinates ⟨x.val.val,hx⟩).1,⟨b j.val+1,above j⟩)).val
  let f (x : B) : X := o (i x) x (owns x)
  have written (j : J) (x : B) (hx : x∈P j) : f x=o j x hx := by
    have e : i x=j := by
      by_contra ne
      exact Set.disjoint_left.mp ((originalCutExteriorBoundaryProof% boundaryPatch_disjoint) C b sep J ne) (owns x) hx
    have same (k : J) (hk : x∈P k) (h : k=j) : o k x hk=o j x hx := by
      subst k
      rfl
    exact same _ _ e
  have fcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let j := i x
    have xi : x∈P j := owns x
    have h : ContinuousOn f (P j) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let g (y : P j) : (C j.val).U := ⟨y.val.val.val,y.property⟩
      have cg : Continuous g := (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      have e : (P j).domRestrict f =
          (fun y : P j=>((C j.val).coordinates.symm (((C j.val).coordinates (g y)).1,⟨b j.val+1,above j⟩)).val) :=
        funext (fun y=>written j y.val y.property)
      rw [e]
      exact continuous_subtype_val.comp ((C j.val).coordinates.symm.continuous.comp
        ((continuous_fst.comp ((C j.val).coordinates.continuous.comp cg)).prodMk continuous_const))
    exact (h x xi).continuousAt ((Pa j).mem_nhds xi)
  have clampRead (j : J) (x : X) (hx : x∈(C j.val).U) :
      (r x).val=(C j.val).clampToCore (b j.val) (hb j.val) x := by
    have ex : ∃ k∈J,x∈(C k).U := ⟨j.val,j.property,hx⟩
    have e : ex.choose=j.val := by
      by_contra ne
      exact Set.disjoint_left.mp (sep ne) ex.choose_spec.2 hx
    rw [rr,actualSpinOriginalSimultaneousCutoffPoint,dite_eq_left ex]
    simp only [e]
  refine ⟨r,⟨f,fcont⟩,?_,?_,?_⟩
  · intro x
    let j := i x
    let w : Y×Ioi (C j.val).lower :=
      (((C j.val).coordinates ⟨x.val.val,owns x⟩).1,⟨b j.val+1,above j⟩)
    have h : f x∈(C j.val).U := ((C j.val).coordinates.symm w).property
    have d : ((C j.val).coordinates ⟨f x,h⟩).2.val=b j.val+1 := by
      change ((C j.val).coordinates ((C j.val).coordinates.symm w)).2.val=b j.val+1
      rw [(C j.val).coordinates.apply_symm_apply]
    intro kin
    have he := kin j.val j.property h
    change ((C j.val).coordinates ⟨f x,h⟩).2.val≤b j.val at he
    rw [d] at he
    linarith only [he]
  · intro x hx
    have h : ¬∀ i∈J,∀ h : x∈(C i).U,((C i).coordinates ⟨x,h⟩).2.val≤b i := hx
    push_neg at h
    obtain ⟨i,ii,ix,gt⟩:=h
    let j : J := ⟨i,ii⟩
    let z := (C i).coordinates ⟨x,ix⟩
    have rr₀ : (r x).val=(C i).clampToCore (b i) (hb i) x := clampRead j x ix
    have ze : (C i).collarClampCoordinates (b i) (hb i) z=(z.1,⟨b i,hb i⟩) := by
      refine Prod.ext (by rfl) ?_
      apply Subtype.ext
      exact min_eq_right gt.le
    have eq : (r x).val=((C i).coordinates.symm (z.1,⟨b i,hb i⟩)).val := by
      rw [rr₀,(C i).clamp_formula_inside (b i) (hb i) x ix,ze]
    exact (native_core_boundary_membership_is_an_original_cut_sphere C b hb sep J (r x)).2 ⟨i,ii,z.1,eq.symm⟩
  · intro x
    let j := i x
    let v : (C j.val).U := ⟨x.val.val,owns x⟩
    let z := (C j.val).coordinates v
    let w : Y×Ioi (C j.val).lower := (z.1,⟨b j.val+1,above j⟩)
    have h : f x∈(C j.val).U := ((C j.val).coordinates.symm w).property
    have he : z.2.val=b j.val :=
      (originalCutExteriorBoundaryProof% boundaryPatch_height) C b hb sep J j x (owns x)
    have clamp : (C j.val).collarClampCoordinates (b j.val) (hb j.val) w=z := by
      refine Prod.ext (by rfl) ?_
      apply Subtype.ext
      change min (b j.val+1) (b j.val)=z.2.val
      rw [min_eq_right (by linarith),he]
    apply Subtype.ext
    change (r (f x)).val=x.val.val
    rw [clampRead j (f x) h,(C j.val).clamp_formula_inside (b j.val) (hb j.val) (f x) h]
    change ((C j.val).coordinates.symm ((C j.val).collarClampCoordinates (b j.val) (hb j.val)
      ((C j.val).coordinates ((C j.val).coordinates.symm w)))).val=x.val.val
    rw [(C j.val).coordinates.apply_symm_apply,clamp,(C j.val).coordinates.symm_apply_apply]

include hb sep in
theorem every_true_boundary_one_cycle_of_the_same_original_finite_truncation_bounds_before_assuming_its_original_angular_manifold_is_a_sphere
    [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (actualCompact : IsCompact (actualCollarTruncationCore C b J))
    (z : NativeChain B 1) (zc : nativeDel1 B z=0) :
    ∃ w : NativeChain B 2,nativeDel2 B w=z := by
  letI : ChartedSpace (EuclideanHalfSpace 3) K := actualNativeCoreHalfChartedSpace C b hb sep J
  letI : LocallyPathConnectedSpace K := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) K
  letI : SimplyConnectedSpace K := actual_finite_physical_collars_keep_truncation_simply_connected C b hb sep J
  have exterior := the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support
    (actualCollarTruncationCore C b J) actualCompact
  obtain ⟨r,i,hit,rb,back⟩:=
    the_same_real_boundary_of_the_original_finite_cut_has_one_continuous_exterior_read_at_the_same_angle_and_the_original_clamp_returns_it_exactly
      C b hb sep J
  exact the_actual_boundary_cycle_bounds_on_its_own_boundary_from_the_real_exterior_section_and_original_ambient_relative_second_vanishing
    (actualCollarTruncationCore C b J) (nativeActualCoreBoundary C b J) exterior i r hit rb back z zc

#print axioms the_actual_boundary_cycle_bounds_on_its_own_boundary_from_the_real_exterior_section_and_original_ambient_relative_second_vanishing
#print axioms the_same_real_boundary_of_the_original_finite_cut_has_one_continuous_exterior_read_at_the_same_angle_and_the_original_clamp_returns_it_exactly
#print axioms every_true_boundary_one_cycle_of_the_same_original_finite_truncation_bounds_before_assuming_its_original_angular_manifold_is_a_sphere
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
