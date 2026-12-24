import C30RSeatSpin.OriginalPhysicalEveryDistinctActualEndAngleHasZeroFirstSingularHomologyBeforeAnySphereIdentification
import C30RSeatSpin.OriginalPhysicalTheSameRealCompactCutGetsItsRelativeSecondFillingAndBoundaryGenerationBeforeAnySphereClassification

/-!
The differently typed honest end collars of one finite old cut are
not matched to a common sphere here. The same radial clamp, with its
literal formula on each original collar, retracts the cut and sends
its strict exterior back to exactly its true boundary. A continuous
exterior read of this boundary uses its original angle on each
disjoint collar. Hence the intrinsic H₂(K,∂K;F₂) vanishes and the
actual boundary components generate every absolute mod-two class.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Tod4
open CategoryTheory Limits
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

universe u v w
variable {X : Type u} {I : Type v} {Y : I→Type w}
  [TopologicalSpace X] [∀i,TopologicalSpace (Y i)]

def actualDistinctOriginalCutBoundary (C : ∀i,ActualTopologicalProductCollar X (Y i))
    (b : I→ℝ) (J : Finset I) : Set (originalDistinctAngularEndCut C b J) :=
  {q | ∃i∈J,∃ h : q.val∈(C i).U,((C i).coordinates ⟨q.val,h⟩).2.val=b i}

private theorem actualDistinctClampWithAllLiteralRows
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    ∃ r : X→X,Continuous r ∧ (∀x,r x∈originalDistinctAngularEndCut C b J) ∧
      (∀x∈originalDistinctAngularEndCut C b J,r x=x) ∧
      ∀i∈J,∀x∈(C i).U,r x=(C i).clampToCore (b i) (hb i) x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨id,continuous_id,fun _ k h=>(Finset.notMem_empty k h).elim,fun _ _=>rfl,
      fun k h=>(Finset.notMem_empty k h).elim⟩
  | @insert i J hj IH =>
    obtain ⟨r,rc,inJ,fix,literal⟩ := IH
    let F := (C i).clampToCore (b i) (hb i)
    refine ⟨F∘r,((C i).actual_collar_clamp_continuous _ _).comp rc,?_,?_,?_⟩
    · intro x k hk
      rcases Finset.mem_insert.mp hk with eq|kj
      · subst k
        exact (C i).clamp_lands_in_actual_truncation (b i) (hb i) (r x)
      · have ne : i≠k := fun e=>hj (e.symm ▸ kj)
        by_cases h : r x∈(C i).U
        · intro h₂
          exact (Set.disjoint_left.mp (sep ne) ((C i).clamp_on_collar_image _ _ h) h₂).elim
        · change (C i).clampToCore (b i) (hb i) (r x)∈(C k).closedCore (b k)
          rw [(C i).clamp_outside_collar_is_identity _ _ h]
          exact inJ x k kj
    · intro x hx
      have h : x∈originalDistinctAngularEndCut C b J := fun k hk=>hx k (Finset.mem_insert_of_mem hk)
      change F (r x)=x
      rw [fix x h]
      exact (C i).clamp_fixes_truncation _ _ (hx i (Finset.mem_insert_self _ _))
    · intro k hk x hx
      rcases Finset.mem_insert.mp hk with eq|kj
      · subst k
        have fin : x∈originalDistinctAngularEndCut C b J := by
          intro k kj kx
          have ne : i≠k := fun e=>hj (e.symm ▸ kj)
          exact (Set.disjoint_left.mp (sep ne) hx kx).elim
        change F (r x)=F x
        rw [fix x fin]
      · have ne : i≠k := fun e=>hj (e.symm ▸ kj)
        have wh : r x∈(C k).U := by
          rw [literal k kj x hx]
          exact (C k).clamp_on_collar_image _ _ hx
        have no : r x∉(C i).U := fun h=>Set.disjoint_left.mp (sep ne) h wh
        change (C i).clampToCore (b i) (hb i) (r x)=(C k).clampToCore (b k) (hb k) x
        rw [(C i).clamp_outside_collar_is_identity _ _ no,literal k kj x hx]

theorem the_one_actual_finite_angular_family_has_its_whole_original_exterior_read_and_clamp_on_the_exact_unreplaced_boundary
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    let S := originalDistinctAngularEndCut C b J
    let B := actualDistinctOriginalCutBoundary C b J
    ∃ (r : C(X,S)) (u : C(B,X)),
      (∀x : S,r x.val=x) ∧ (∀x : B,u x∈Sᶜ) ∧ MapsTo r Sᶜ B ∧
      ∀x : B,r (u x)=x.val := by
  classical
  intro S B
  obtain ⟨r₀,rc,ranges,fix,rows⟩ := actualDistinctClampWithAllLiteralRows C b hb sep J
  let r : C(X,S) := ⟨fun x=>⟨r₀ x,ranges x⟩,rc.subtype_mk _⟩
  let P (i : J) : Set B := {x | x.val.val∈(C i.val).U}
  have cover (x : B) : ∃ i : J,x∈P i := by
    obtain ⟨i,hi,xi,_⟩ := x.property
    exact ⟨⟨i,hi⟩,xi⟩
  have sep' (i j : J) (n : i≠j) : Disjoint (P i) (P j) := by
    have n' : i.val≠j.val := fun h=>n (Subtype.ext h)
    exact Set.disjoint_left.mpr (fun _ hi hj=>Set.disjoint_left.mp (sep n') hi hj)
  have Po (i : J) : IsOpen (P i) := (C i.val).U.isOpen.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  let i (x : B) : J := Classical.choose (cover x)
  have owns (x : B) : x∈P (i x) := Classical.choose_spec (cover x)
  have he (j : J) (x : B) (hx : x∈P j) :
      ((C j.val).coordinates ⟨x.val.val,hx⟩).2.val=b j.val := by
    obtain ⟨k,kh,hk,e⟩ := x.property
    have kj : k=j.val := by
      by_contra n
      exact Set.disjoint_left.mp (sep n) hk hx
    subst k
    exact e
  have above (j : J) : (C j.val).lower < b j.val+1 :=
    (hb j.val).trans (lt_add_of_pos_right _ zero_lt_one)
  let A (j : J) (x : B) (hx : x∈P j) : X :=
    ((C j.val).coordinates.symm (((C j.val).coordinates ⟨x.val.val,hx⟩).1,⟨b j.val+1,above j⟩)).val
  let f (x : B) : X := A (i x) x (owns x)
  have written (j : J) (x : B) (hx : x∈P j) : f x=A j x hx := by
    have eq : i x=j := by
      by_contra ne
      exact Set.disjoint_left.mp (sep' _ _ ne) (owns x) hx
    have aux (k : J) (hk : x∈P k) (h : k=j) : A k x hk=A j x hx := by
      subst k
      rfl
    exact aux _ _ eq
  have fc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let j := i x
    have hx : x∈P j := owns x
    have F : ContinuousOn f (P j) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let g (y : P j) : (C j.val).U := ⟨y.val.val.val,y.property⟩
      have gc : Continuous g :=
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      have H : (P j).domRestrict f =
          (fun y : P j=>((C j.val).coordinates.symm (((C j.val).coordinates (g y)).1,⟨b j.val+1,above j⟩)).val) :=
        funext fun y=>written j y.val y.property
      rw [H]
      exact continuous_subtype_val.comp ((C j.val).coordinates.symm.continuous.comp
        ((continuous_fst.comp ((C j.val).coordinates.continuous.comp gc)).prodMk continuous_const))
    exact (F x hx).continuousAt ((Po j).mem_nhds hx)
  refine ⟨r,⟨f,fc⟩,fun x=>Subtype.ext (fix x.val x.property),?_,?_,?_⟩
  · intro x
    let j := i x
    let w : Y j.val × Ioi (C j.val).lower :=
      (((C j.val).coordinates ⟨x.val.val,owns x⟩).1,⟨b j.val+1,above j⟩)
    have h : f x∈(C j.val).U := ((C j.val).coordinates.symm w).property
    intro inside
    have d := inside j.val j.property h
    change ((C j.val).coordinates ((C j.val).coordinates.symm w)).2.val≤b j.val at d
    rw [(C j.val).coordinates.apply_symm_apply] at d
    change b j.val+1≤b j.val at d
    linarith only [d]
  · intro x hx
    have h : ¬∀k∈J,∀hk : x∈(C k).U,((C k).coordinates ⟨x,hk⟩).2.val≤b k := hx
    push Not at h
    obtain ⟨j,hj,xj,lt⟩ := h
    let w := (C j).coordinates ⟨x,xj⟩
    let v : Y j × Ioi (C j).lower := (w.1,⟨b j,hb j⟩)
    have clamp : (C j).collarClampCoordinates (b j) (hb j) w=v := by
      refine Prod.ext (by rfl) ?_
      apply Subtype.ext
      exact min_eq_right lt.le
    have eq : (r x).val=((C j).coordinates.symm v).val := by
      change r₀ x=_
      rw [rows j hj x xj,(C j).clamp_formula_inside (b j) (hb j) x xj,clamp]
    have col : (r x).val∈(C j).U := by
      rw [eq]
      exact ((C j).coordinates.symm v).property
    refine ⟨j,hj,col,?_⟩
    have pt : (⟨(r x).val,col⟩ : (C j).U)=(C j).coordinates.symm v := Subtype.ext eq
    rw [pt,(C j).coordinates.apply_symm_apply]
  · intro x
    let j := i x
    let w := (C j.val).coordinates ⟨x.val.val,owns x⟩
    let v : Y j.val × Ioi (C j.val).lower := (w.1,⟨b j.val+1,above j⟩)
    have col : f x∈(C j.val).U := ((C j.val).coordinates.symm v).property
    have clamp : (C j.val).collarClampCoordinates (b j.val) (hb j.val) v=w := by
      refine Prod.ext (by rfl) ?_
      apply Subtype.ext
      change min (b j.val+1) (b j.val)=w.2.val
      rw [min_eq_right (by linarith),he j x (owns x)]
    apply Subtype.ext
    change r₀ (f x)=x.val.val
    rw [rows j.val j.property (f x) col,(C j.val).clamp_formula_inside (b j.val) (hb j.val) (f x) col]
    change ((C j.val).coordinates.symm ((C j.val).collarClampCoordinates (b j.val) (hb j.val)
      ((C j.val).coordinates ((C j.val).coordinates.symm v)))).val=x.val.val
    rw [(C j.val).coordinates.apply_symm_apply,clamp,(C j.val).coordinates.symm_apply_apply]

private theorem actualDistinctCutLocallyPathConnected
    {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace X]
    (i : C(P,X)) (r : C(X,P)) (left : LeftInverse r i) : LocallyPathConnectedSpace P := by
  refine ⟨fun x=>?_⟩
  rw [Filter.hasBasis_self]
  intro U hU
  have rc : Tendsto r (𝓝 (i x)) (𝓝 x) := by
    have p : Tendsto r (𝓝 (i x)) (𝓝 (r (i x))) := r.continuous.continuousAt (x:=i x)
    rw [left x] at p
    exact p
  obtain ⟨W,⟨Wn,Wp⟩,incl⟩ := (path_connected_basis (i x)).mem_iff.mp (rc hU)
  have wn : i ⁻¹' W∈𝓝 x := i.continuous.continuousAt.preimage_mem_nhds Wn
  refine ⟨r '' W,?_,Wp.image r.continuous,?_⟩
  · apply Filter.mem_of_superset wn
    intro z hz
    exact ⟨i z,hz,left z⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact incl hz

theorem every_actual_distinct_old_angular_boundary_class_generates_the_absolute_second_class_of_the_same_compact_cut_before_any_sphere_replacement
    [T2Space X] [LocallyCompactSpace X] [ChartedSpace SpaceModel X] [SimplyConnectedSpace X]
    (C : ∀i,ActualTopologicalProductCollar X (Y i)) (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I)
    (compact : IsCompact (originalDistinctAngularEndCut C b J)) :
    let S := originalDistinctAngularEndCut C b J
    let B := actualDistinctOriginalCutBoundary C b J
    IsZero (originalRelativeSingularH2 B) ∧
      ∀ c : NativeChain S 2,nativeDel2 S c=0→
        ∃ (v : NativeChain B 2) (w : NativeChain S 3),
          nativeDel2 B v=0 ∧ c=nativeSubspacePush B 2 v+nativeDel3 S w := by
  intro S B
  obtain ⟨r,u,rFix,out,returns,back⟩ :=
    the_one_actual_finite_angular_family_has_its_whole_original_exterior_read_and_clamp_on_the_exact_unreplaced_boundary C b hb sep J
  let inc : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have left : LeftInverse r inc := rFix
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace SpaceModel _
  letI : LocallyPathConnectedSpace S := actualDistinctCutLocallyPathConnected inc r left
  letI : SimplyConnectedSpace S := actual_simply_connected_retract inc r inc.continuous r.continuous left
  have ambient := the_original_three_dimensional_orbit_carrier_has_zero_relative_second_group_on_its_actual_simply_connected_compact_support S compact
  have fill (z : NativeChain B 1) (zc : nativeDel1 B z=0) :
      ∃ v : NativeChain B 2,nativeDel2 B v=z :=
    the_actual_boundary_cycle_bounds_on_its_own_boundary_from_the_real_exterior_section_and_original_ambient_relative_second_vanishing
      S B ambient u r out returns back z zc
  have rel := the_actual_compact_pair_has_its_relative_second_vanishing_from_its_own_boundary_fillings_and_unchanged_exterior_clamp
    S compact B r rFix returns fill
  refine ⟨rel,?_⟩
  intro c cc
  have h := (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact B).1 rel
  obtain ⟨v,vc,w,eq⟩ := native_boundary_cycles_cover_absolute_two_classes_of_the_same_pair B h c cc
  exact ⟨v,w,vc,eq⟩

#print axioms the_one_actual_finite_angular_family_has_its_whole_original_exterior_read_and_clamp_on_the_exact_unreplaced_boundary
#print axioms every_actual_distinct_old_angular_boundary_class_generates_the_absolute_second_class_of_the_same_compact_cut_before_any_sphere_replacement
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
