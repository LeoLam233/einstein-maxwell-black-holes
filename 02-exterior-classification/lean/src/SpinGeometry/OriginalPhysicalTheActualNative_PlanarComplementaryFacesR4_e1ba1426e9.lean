import C30RSeatSpin.OriginalPhysicalTheSameFiniteLocalSignSectorsGiveFinitelyManyComplementaryFacesR2
import C30RSeatSpin.OriginalPhysicalEveryPointOfOneTrueAngularCircleHasItsOwnSignedNativeRadialRoomR3
import C30RSeatSpin.OriginalPhysicalEveryTrueTransverseAngularCrossingHasItsOwnSmoothTwoSignedLevelRoomR2

/-! In the same native contour arrangement, keep all other closed original
contours out of the local sector room. If one contour is present, its own
signed radius gives two possible sides; if two are present, their two
original signed radial levels give all four. The actual faces of the
original union are therefore finite, and each already has its original
planar chart with compact closure. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
local notation "E" => OriginalNativeAnglePlane
variable {X : Type*} [TopologicalSpace X]

private theorem actual_native_angular_sector_room_can_omit_all_inactive_original_contours
    {I : Type*} [Finite I] (C : I→Set X) (closed : ∀i,IsClosed (C i))
    (p : X) (L : Finset I) (two : Bool)
    (active : ∀i,p∈C i→i∈L)
    (e : OpenPartialHomeomorph X E) (ep : p∈e.source)
    (signed : ∀q∈e.source,(∀i∈L,q∉C i)↔(e q).1≠0 ∧ (two=true→(e q).2≠0)) :
    Nonempty (ActualNativeAngularLocalSectorRoom ((⋃i,C i)ᶜ) p) := by
  classical
  let O := (⋃i : I,if i∈L then (∅ : Set X) else C i)ᶜ
  have c : IsOpen O := (isClosed_iUnion_of_finite (fun i : I=>by
    by_cases h : i∈L
    · simp [h]
    · simpa [h] using closed i)).isOpen_compl
  have own : p∈O := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_cases yes : i∈L
    · simpa [yes] using hi
    · exact yes (active i (by simpa [yes] using hi))
  let f := e.restr O
  have fs : f.source=e.source∩O := e.restr_source' _ c
  apply a_true_angular_native_room_whose_original_obstructions_are_one_or_two_signed_axes_has_at_most_four_original_sectors
    ((⋃i,C i)ᶜ) p f (by rw [fs]; exact ⟨ep,own⟩) two
  intro q hq
  have ht : q∈e.source∩O := fs ▸ hq
  have other (i : I) (hi : i∉L) : q∉C i := by
    intro h
    apply ht.2
    exact mem_iUnion.mpr ⟨i,by simpa [hi] using h⟩
  change q∈(⋃i,C i)ᶜ ↔ (e q).1≠0 ∧ (two=true→(e q).2≠0)
  rw [←signed q ht.1]
  constructor
  · exact fun h i _ hi=>h (mem_iUnion.mpr ⟨i,hi⟩)
  · intro h H
    obtain ⟨i,hi⟩ := mem_iUnion.mp H
    by_cases n : i∈L
    · exact h i n hi
    · exact other i n hi

theorem the_whole_actual_native_angular_contour_arrangement_has_its_own_finite_family_of_planar_complementary_faces
    [T2Space X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r)
    (native : ∀i,(D i).chart=chartAt E (D i).center)
    (cover : ∀ x,∃ i∈P,x∈(D i).actualOpenDisc (r i)) :
    let U := originalActualAngularContourComplement P D r
    {F : Set X | ∃x∈U,F=connectedComponentIn U x}.Finite ∧
    ∀ x∈U,let F := connectedComponentIn U x
      IsOpen F ∧ ∃ i∈P,F⊆(D i).actualOpenDisc (r i) ∧
        closure F⊆(D i).actualClosedDisc (r i) ∧
        IsCompact (closure F) ∧ closure F⊆(D i).chart.source := by
  classical
  let I := ↥P
  let C (i : I) := (D i.val).actualContour (r i.val)
  intro U
  have rpos (i : I) : 0<r i.val ∧ r i.val≤(D i.val).limit :=
    ⟨(D i.val).inner_pos.trans (H.1 i.val i.property).1,(H.1 i.val i.property).2.le⟩
  have cl (i : I) : IsClosed (C i) :=
    ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact (rpos i).1.le (rpos i).2).2.isClosed
  have Uo : IsOpen U := (isClosed_iUnion_of_finite cl).isOpen_compl
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  have ne {i j : I} (h : i≠j) : i.val≠j.val := fun eq=>h (Subtype.ext eq)
  have exactLevel (i : I) (q : X) (hq : q∈(D i.val).chart.source) :
      q∈C i ↔ originalAngularDiscRadiusSq ((D i.val).chart (D i.val).center) ((D i.val).chart q)=r i.val^2 := by
    change q∈(D i.val).actualContour (r i.val) ↔ _
    rw [(D i.val).the_actual_native_contour_is_exactly_the_original_chart_radial_level (rpos i).1 (rpos i).2]
    exact ⟨fun h=>h.2,fun h=>⟨hq,h⟩⟩
  have inChart (i : I) {q:X} (hq : q∈C i) : q∈(D i.val).chart.source :=
    ((D i.val).the_actual_native_contour_is_exactly_the_original_chart_radial_level (rpos i).1 (rpos i).2).le hq |>.1
  have locals (p : X) : Nonempty (ActualNativeAngularLocalSectorRoom U p) := by
    by_cases off : p∈U
    · have m := Uo.mem_nhds off
      obtain ⟨V,⟨Vo,pm,pc⟩,inner⟩ := (isOpen_isPathConnected_basis p).mem_iff.mp m
      exact ⟨⟨V,Vo,pm,fun _=>V,fun _=>inner,fun _=>(IsPathConnected.isConnected pc).isPreconnected,
        fun q hq=>mem_iUnion.mpr ⟨(false,false),hq.1⟩⟩⟩
    have hits : p∈⋃i:I,C i := by
      by_contra none
      exact off none
    obtain ⟨i,hi⟩ := mem_iUnion.mp hits
    have one (justThis : ∀j,p∈C j→j=i) : Nonempty (ActualNativeAngularLocalSectorRoom U p) := by
      obtain ⟨e,ep,_,_,read⟩ :=
        one_actual_angular_circle_has_a_signed_squared_radius_coordinate_in_its_own_native_open_room
          (D i.val) (rpos i).1 (rpos i).2 p hi
      let A := (D i.val).chart.trans e
      have Ap : p∈A.source := ⟨inChart i hi,ep⟩
      change Nonempty (ActualNativeAngularLocalSectorRoom ((⋃k:I,C k)ᶜ) p)
      apply actual_native_angular_sector_room_can_omit_all_inactive_original_contours C cl p ({i}:Finset I) false
        (fun j h=>Finset.mem_singleton.mpr (justThis j h)) A Ap
      intro q hq
      have hqc : q∈(D i.val).chart.source := hq.1
      have eq : (A q).1=originalAngularDiscRadiusSq ((D i.val).chart (D i.val).center) ((D i.val).chart q)-r i.val^2 :=
        read _
      have row : q∉C i ↔ (A q).1≠0 := by rw [eq,sub_ne_zero]; exact not_congr (exactLevel i q hqc)
      constructor
      · intro h
        exact ⟨row.mp (h i (Finset.mem_singleton_self i)),fun contra=>False.elim (Bool.false_ne_true contra)⟩
      · rintro ⟨h,_⟩ j hj
        rw [Finset.mem_singleton.mp hj]
        exact row.mpr h
    have double (j k : I) (hj : p∈C j) (hk : p∈C k) (jk : j≠k)
        (u v : ℝ) (atj : (D j.val).realCircle (r j.val) u=p)
        (atk : (D k.val).realCircle (r k.val) v=p)
        (tr : deriv (angularDiscReadsAlongNativeContour (D j.val) (D k.val) (r k.val)) v≠0) :
        Nonempty (ActualNativeAngularLocalSectorRoom U p) := by
      obtain ⟨e,ep,_,read,stay,_⟩ :=
        the_same_two_transverse_actual_angular_contours_have_one_native_smooth_coordinate_room_by_their_own_signed_levels
          (D j.val) (D k.val) (native j.val) (native k.val) (r j.val) (r k.val) u v
          (rpos j).1 (rpos j).2 (rpos k).1 (rpos k).2 (atj.trans atk.symm) tr
      let A := (D k.val).chart.trans e
      have eP : (D k.val).chart p∈e.source := by
        change (D k.val).chart ((D k.val).realCircle (r k.val) v)∈e.source at ep
        rwa [atk] at ep
      have Ap : p∈A.source := ⟨inChart k hk,eP⟩
      have active (l : I) (hl : p∈C l) : l∈({j,k}:Finset I) := by
        by_contra n
        have nj : j≠l := fun e=>n (Finset.mem_insert.mpr (Or.inl e.symm))
        have nk : k≠l := fun e=>n (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e.symm)))
        exact H.2.2.1 _ j.property _ k.property _ l.property (ne jk) (ne nj) (ne nk) p hj hk hl
      change Nonempty (ActualNativeAngularLocalSectorRoom ((⋃i:I,C i)ᶜ) p)
      apply actual_native_angular_sector_room_can_omit_all_inactive_original_contours C cl p ({j,k}:Finset I) true active A Ap
      intro q hq
      have qs : q∈(D k.val).chart.source := hq.1
      have eq : (D k.val).chart.symm ((D k.val).chart q)=q := (D k.val).chart.left_inv qs
      have qj : q∈(D j.val).chart.source := by
        have h := (stay hq.2).2
        change (D k.val).chart.symm ((D k.val).chart q)∈(D j.val).chart.source at h
        rwa [eq] at h
      have cout : A q=
          (originalAngularDiscRadiusSq ((D j.val).chart (D j.val).center) ((D j.val).chart q)-r j.val^2,
           originalAngularDiscRadiusSq ((D k.val).chart (D k.val).center) ((D k.val).chart q)-r k.val^2) := by
        change e ((D k.val).chart q)=_
        simp only [read, eq]
      have left : q∉C j ↔ (A q).1≠0 := by rw [cout,sub_ne_zero]; exact not_congr (exactLevel j q qj)
      have right : q∉C k ↔ (A q).2≠0 := by rw [cout,sub_ne_zero]; exact not_congr (exactLevel k q qs)
      constructor
      · intro h
        exact ⟨left.mp (h j (Finset.mem_insert_self _ _)),
          fun _=>right.mp (h k (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))⟩
      · intro h l hl
        rcases Finset.mem_insert.mp hl with e|e
        · exact e.symm ▸ left.mpr h.1
        · exact (Finset.mem_singleton.mp e).symm ▸ right.mpr (h.2 rfl)
    by_cases others : ∃j:I,j≠i ∧ p∈C j
    · obtain ⟨j,neq,hj⟩ := others
      have savedI := hi
      obtain ⟨u,hu,eu⟩ := savedI
      have savedJ := hj
      obtain ⟨v,hv,ev⟩ := savedJ
      rcases H.2.2.2 _ i.property _ j.property (ne neq.symm) u hu v hv (eu.trans ev.symm) with tr|tr
      · exact double i j hi hj neq.symm u v eu ev tr
      · exact double j i hj hi neq v u ev eu tr
    · exact one (fun j hj=>by by_contra bad; exact others ⟨j,bad,hj⟩)
  refine ⟨the_same_compact_original_carrier_covered_by_local_finite_sector_rooms_has_only_finitely_many_actual_complement_faces U locals,?_⟩
  intro x hx
  letI : LocallyConnectedSpace X := inferInstance
  exact every_connected_complementary_piece_of_the_original_contour_network_and_its_closure_stay_in_one_actual_planar_chart
    P D r (fun i hi=>rpos ⟨i,hi⟩) cover x hx

#print axioms the_whole_actual_native_angular_contour_arrangement_has_its_own_finite_family_of_planar_complementary_faces
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
