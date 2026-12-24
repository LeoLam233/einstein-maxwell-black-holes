import C30RSeatSpin.OriginalPhysicalActualSimplyConnectedCompactCutItselfHasZeroRelativeSecondHomology

/-! C30R L2479–2483 on the original, possibly differently typed angular
components. The compact cut is a genuine retract by its own separate
radial clamping maps. Its true exterior has zero first mod-two singular
homology by the already established ambient relative second vanishing.
Each particular old angle is a literal retract of that exterior:
insert along one real exterior level and read the original angle.
No component is declared spherical and no identification between
two different end angle types is selected. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u v w
variable {X : Type u} {I : Type v} {Y : I→Type w}
  [TopologicalSpace X] [∀ i,TopologicalSpace (Y i)]

def originalDistinctAngularEndCut (C : ∀i,ActualTopologicalProductCollar X (Y i))
    (b : I→ℝ) (J : Finset I) : Set X :=
  {x | ∀i∈J,x∈(C i).closedCore (b i)}

theorem the_original_finite_family_of_differently_typed_physical_end_collars_retracts_onto_its_same_actual_cut
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    ∃ r : X→X, Continuous r ∧ (∀x,r x∈originalDistinctAngularEndCut C b J) ∧
      ∀x∈originalDistinctAngularEndCut C b J,r x=x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨id,continuous_id,fun _ i hi=>(Finset.notMem_empty i hi).elim,fun _ _=>rfl⟩
  | @insert i J hj IH =>
    obtain ⟨r,rc,atJ,rid⟩:=IH
    let s := (C i).clampToCore (b i) (hb i) ∘ r
    refine ⟨s,((C i).actual_collar_clamp_continuous _ _).comp rc,?_,?_⟩
    · intro x k hk
      rcases Finset.mem_insert.mp hk with e|kj
      · subst k
        exact (C i).clamp_lands_in_actual_truncation (b i) (hb i) (r x)
      · have ne : i≠k := fun e=>hj (e.symm ▸ kj)
        by_cases h : r x∈(C i).U
        · intro h₂
          exact (Set.disjoint_left.mp (sep ne) ((C i).clamp_on_collar_image _ _ h) h₂).elim
        · change (C i).clampToCore (b i) (hb i) (r x)∈(C k).closedCore (b k)
          rw [(C i).clamp_outside_collar_is_identity _ _ h]
          exact atJ x k kj
    · intro x hx
      have h : x∈originalDistinctAngularEndCut C b J := fun k hk=>hx k (Finset.mem_insert_of_mem hk)
      change (C i).clampToCore (b i) (hb i) (r x)=x
      rw [rid x h]
      exact (C i).clamp_fixes_truncation (b i) (hb i) (hx i (Finset.mem_insert_self _ _))

private theorem the_actual_retract_of_an_original_locally_path_connected_space_has_its_own_true_local_path_connectedness
    {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace X]
    (i : C(P,X)) (r : C(X,P)) (left : LeftInverse r i) :
    LocallyPathConnectedSpace P := by
  refine ⟨fun x=>?_⟩
  rw [Filter.hasBasis_self]
  intro U hU
  have rc : Tendsto r (𝓝 (i x)) (𝓝 x) := by
    have p : Tendsto r (𝓝 (i x)) (𝓝 (r (i x))) :=
      r.continuous.continuousAt (x:=i x)
    rw [left x] at p
    exact p
  have h : r ⁻¹' U∈𝓝 (i x) := rc hU
  obtain ⟨W,⟨Wn,Wp⟩,incl⟩:=(path_connected_basis (i x)).mem_iff.mp h
  have wn : i ⁻¹' W∈𝓝 x := i.continuous.continuousAt.preimage_mem_nhds Wn
  refine ⟨r '' W,?_,Wp.image r.continuous,?_⟩
  · apply Filter.mem_of_superset wn
    intro z hz
    exact ⟨i z,hz,left z⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact incl hz

theorem actual_relative_second_vanishing_of_the_same_original_carrier_fills_every_real_one_cycle_in_its_strict_exterior
    [SimplyConnectedSpace X] (K : Set X) (rel : OriginalActualRelativeDegreeAllBound Kᶜ 1)
    (z : NativeChain (Kᶜ : Set X) 1) (zc : nativeDel1 (Kᶜ : Set X) z=0) :
    ∃ v : NativeChain (Kᶜ : Set X) 2,nativeDel2 (Kᶜ : Set X) v=z := by
  let D := Kᶜ
  let j : C(D,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let q := nativeChainPush j 1 z
  have h : nativeDel1 X q=0 := by
    change nativeDel1 X (nativeChainPush j 1 z)=0
    rw [original_true_one_boundary_pays_its_same_actual_two_endpoint_push,zc,map_zero]
  obtain ⟨w,ww⟩:=native_mod_two_one_cycles_bound q h
  have closed : originalActualRelativeDegreeCycle D 1 w := by
    change originalStandardDegreeBoundary X 1 w∈originalChainIn D 1
    rw [original_standard_degree_boundary_two_is_the_same_native_boundary,ww]
    exact ⟨z,rfl⟩
  obtain ⟨a,hw⟩:=rel w closed
  obtain ⟨v,hv⟩:=hw
  change nativeChainPush j 2 v=w+originalStandardDegreeBoundary X 2 a at hv
  rw [original_standard_degree_boundary_three_is_the_same_native_boundary] at hv
  refine ⟨v,nativeChainPush_injective j Subtype.val_injective 1 ?_⟩
  rw [←nativeDel2_push,hv,map_add,ww,nativeDel2_del3,add_zero]

theorem every_original_differently_typed_end_in_the_same_actual_compact_truncation_has_zero_first_singular_homology_in_its_own_unreplaced_angular_coordinates
    [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)
    (realCompact : IsCompact (originalDistinctAngularEndCut C b J))
    (i : I) (hi : i∈J) (base : Y i)
    (z : NativeChain (Y i) 1) (zc : nativeDel1 (Y i) z=0) :
    ∃ v : NativeChain (Y i) 2,nativeDel2 (Y i) v=z := by
  classical
  let K := originalDistinctAngularEndCut C b J
  let D := Kᶜ
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace SpaceModel _
  let inc : C(K,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨r,rc,inK,fix⟩:=the_original_finite_family_of_differently_typed_physical_end_collars_retracts_onto_its_same_actual_cut C b hb sep J
  let rK : C(X,K) := ⟨fun x=>⟨r x,inK x⟩,rc.subtype_mk _⟩
  have left : LeftInverse rK inc := fun x=>Subtype.ext (fix x.val x.property)
  letI : SimplyConnectedSpace K := actual_simply_connected_retract inc rK inc.continuous rK.continuous left
  letI : LocallyPathConnectedSpace K := the_actual_retract_of_an_original_locally_path_connected_space_has_its_own_true_local_path_connectedness inc rK left
  have ext : OriginalActualRelativeDegreeAllBound D 1 :=
    the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support K realCompact
  let h : Ioi (C i).lower := ⟨b i+1,(hb i).trans (lt_add_of_pos_right _ zero_lt_one)⟩
  let e (q : Y i) : X := ((C i).coordinates.symm (q,h)).val
  have ei (q : Y i) : e q∈(C i).U := ((C i).coordinates.symm (q,h)).property
  have away (q : Y i) : e q∈D := by
    intro inside
    have A := inside i hi (ei q)
    change ((C i).coordinates ((C i).coordinates.symm (q,h))).2.val≤b i at A
    rw [(C i).coordinates.apply_symm_apply] at A
    change b i+1≤b i at A
    linarith only [A]
  let j : C(Y i,D) := ⟨fun q=>⟨e q,away q⟩,(continuous_subtype_val.comp
    ((C i).coordinates.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let O (k : I) : Set D := Subtype.val ⁻¹' ((C k).U : Set X)
  have Oo (k : I) : IsOpen (O k) := (C k).U.isOpen.preimage continuous_subtype_val
  have cover (x : D) : ∃ k∈J,x∈O k := by
    by_contra h
    apply x.property
    intro k kj hx
    exact (h ⟨k,kj,hx⟩).elim
  let a (x : D) : Y i := if s : x∈O i then ((C i).coordinates ⟨x.val,s⟩).1 else base
  have aIn (x : D) (hx : x∈O i) : a x=((C i).coordinates ⟨x.val,hx⟩).1 := dite_eq_left hx
  have aOut (x : D) (hx : x∉O i) : a x=base := dite_eq_right hx
  have ac : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x∈O i
    · have h : ContinuousOn a (O i) := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        let g : O i→(C i).U := fun y=>⟨y.val.val,y.property⟩
        have gc : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        have eq : (O i).domRestrict a=(fun y : O i=>((C i).coordinates (g y)).1) :=
          funext (fun y=>aIn y.val y.property)
        rw [eq]
        exact continuous_fst.comp ((C i).coordinates.continuous.comp gc)
      exact (h x hx).continuousAt ((Oo i).mem_nhds hx)
    · obtain ⟨k,_,kx⟩:=cover x
      have ne : k≠i := fun e=>hx (e ▸ kx)
      apply continuousAt_const.congr
      filter_upwards [(Oo k).mem_nhds kx] with y yk
      exact (aOut y (fun yi=>Set.disjoint_left.mp (sep ne) yk yi)).symm
  let ar : C(D,Y i) := ⟨a,ac⟩
  have check : ar.comp j=ContinuousMap.id (Y i) := by
    apply ContinuousMap.ext
    intro q
    have hq : j q∈O i := ei q
    change a (j q)=q
    rw [aIn _ hq]
    change ((C i).coordinates ((C i).coordinates.symm (q,h))).1=q
    rw [(C i).coordinates.apply_symm_apply]
  let vertex : NativeVertices (Y i)→ₗ[ZMod 2] NativeVertices D :=
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) j
  have sameBoundary : (nativeDel1 D).comp (nativeChainPush j 1)=vertex.comp (nativeDel1 (Y i)) := by
    apply Finsupp.lhom_ext
    intro p a
    have repr : Finsupp.single p a=a • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,nativeDel1_on_pointed_simplex,
      ContinuousMap.comp_apply,map_sub]
    simp [vertex,Finsupp.mapDomain_single]
  have closed : nativeDel1 D (nativeChainPush j 1 z)=0 := by
    change ((nativeDel1 D).comp (nativeChainPush j 1)) z=0
    rw [sameBoundary,LinearMap.comp_apply,zc,map_zero]
  obtain ⟨v,hv⟩:=actual_relative_second_vanishing_of_the_same_original_carrier_fills_every_real_one_cycle_in_its_strict_exterior K ext _ closed
  refine ⟨nativeChainPush ar 2 v,?_⟩
  rw [nativeDel2_push,hv]
  have exactPush : (nativeChainPush ar 1).comp (nativeChainPush j 1)=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro q r
    have rg : Finsupp.single q r=r • nativeGenerator q := by simp [nativeGenerator,Finsupp.smul_single]
    rw [rg,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,LinearMap.id_apply,
      ←ContinuousMap.comp_assoc,check,ContinuousMap.id_comp]
  exact LinearMap.congr_fun exactPush z

#print axioms the_original_finite_family_of_differently_typed_physical_end_collars_retracts_onto_its_same_actual_cut
#print axioms actual_relative_second_vanishing_of_the_same_original_carrier_fills_every_real_one_cycle_in_its_strict_exterior
#print axioms every_original_differently_typed_end_in_the_same_actual_compact_truncation_has_zero_first_singular_homology_in_its_own_unreplaced_angular_coordinates
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
