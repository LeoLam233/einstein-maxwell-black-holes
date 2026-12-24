import TOD4_TOD5_S1_ACTUAL_ORIGINAL_COMPACT_PHYSICAL_FOOTPRINT_PRODUCES_ONE_SMOOTH_FUTURE_OBSERVER_ON_ONE_OPEN_NEIGHBORHOOD
import TOD4_TOD5_S1_ACTUAL_EVERY_RAW_COMPACT_LABEL_CUT_HAS_ONE_COMPACT_NEIGHBORING_CARRIER_INSIDE_ITS_TRUE_WINDOW_R2
import TOD4_TOD5_S1_ACTUAL_TRUE_COMPACT_PHYSICAL_BASE_PRODUCES_FINITE_LOG_ROOMS_WITH_ONE_SHARED_OPEN_DIAGONAL_CONSTRAINT_R4
import TOD4_TOD5_S1_ACTUAL_RAW_ORIGINAL_COMPACT_CARRIER_PAYS_OPEN_DIAGONAL_ROOM_AND_A_FULL_SMOOTH_PHYSICAL_RETURN_ATLAS_R2
import TOD4_TOD5_S1_ACTUAL_ONE_ACTUAL_AUXILIARY_EXP_AND_TRUE_LOG_PARTITION_EXTEND_THE_ENTIRE_COPIED_RETURN_TO_A_SMOOTH_PHYSICAL_PROJECTION_R2
import TOD4_TOD5_S1_ACTUAL_SMOOTH_PHYSICAL_EXTENDED_PROJECTION_RETAINS_THE_TRUE_RETURN_VALUE_AND_INVERTIBLE_JET_ON_THE_SAME_CLOSED_SIDE_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 4300000 in
/-- The original compact separated cut constructs its own
thickened projection in the original manifold. It is the actual
inward copy followed by smooth continuation of the original
physical return through the shared smooth auxiliary Exp. On the
true copied old side it returns exactly the same original point,
and its actual Frechet jets are invertible around every copied point
of the original compact set. -/
theorem ClassificationInput.actualS1_raw_original_compact_labelled_cut_constructs_its_true_thickened_physical_projection
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let I : Set L := {x | x.point∈H.outside}
    ∀ C : Set L,IsCompact C→
      ∃ (K : Set L) (f : K→M) (Y U : Set M) (π : M→M),
        IsCompact K∧C⊆interior K∧IsClosedEmbedding f ∧ range f⊆H.outside ∧
        IsOpen Y∧IsOpen U∧U=f '' (Subtype.val ⁻¹' (interior K∩I)) ∧
        (∀ x : K,x.val∈C→f x∈Y)∧ ContMDiffOn STModel STModel ∞ π Y ∧
        (∀ x : K,f x∈Y→π (f x)=x.val.point)∧
        ∀ x : K,x.val∈C→
          ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
            HasFDerivAt ((extChartAt STModel x.val.point)∘π∘(extChartAt STModel (f x)).symm)
              J.toContinuousLinearMap (extChartAt STModel (f x) (f x)) := by
  classical
  intro L I C Cc
  obtain ⟨K,Kc,_,CK,_⟩ := H.actualS1_original_compact_label_cut_has_one_larger_true_compact_carrier
    C univ Cc isOpen_univ (subset_univ _)
  let P := (fun x : L=>x.point) '' K
  have Pc : IsCompact P := Kc.image OriginalExteriorSideGerm.point_continuous
  obtain ⟨O,V,Oo,PO,VS,VT⟩ :=
    H.actualS1_raw_compact_physical_footprint_has_one_smooth_original_future_observer_on_an_open_room P Pc
  have VT' (x : M) (X : x∈O) : H.g x (V x) (V x)<0 := (VT x X).1
  obtain ⟨B,R,D,W,Wo,diag,_,cover,pair,agree⟩ :=
    H.actualS1_compact_actual_footprint_constructs_finite_native_log_cover_and_one_open_pair_condition V O Oo VT' VS P Pc PO
  obtain ⟨i,U,F,fE,Uo,_,UE,FR,ret⟩ :=
    H.actualS1_raw_compact_labels_choose_inward_copy_inside_any_open_physical_diagonal_with_a_full_return_atlas
      K Kc W Wo (fun x X=>diag x.point ⟨x,X,rfl⟩)
  let f : K→M := Subtype.val∘i
  let T := range f
  let G := f '' (Subtype.val ⁻¹' C)
  let a (x : C) : K := ⟨x.val,interior_subset (CK x.property)⟩
  have ac : Continuous a := continuous_subtype_val.subtype_mk _
  have fC : Continuous f := fE.continuous
  have G' : range (f∘a)=G := by
    ext x; constructor
    · rintro ⟨y,rfl⟩
      exact ⟨a y,y.property,rfl⟩
    · rintro ⟨y,Y,rfl⟩
      exact ⟨⟨y.val,Y⟩,rfl⟩
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp Cc
  have Gc : IsCompact G := by rw [←G']; exact isCompact_range (fC.comp ac)
  have Gsub : G⊆T := by rintro _ ⟨x,X,rfl⟩; exact mem_range_self x
  have near (x : T) : (x.val,F x)∈W := by
    obtain ⟨a,ha⟩ := x.property
    have E : x=(⟨f a,mem_range_self a⟩ : T) := Subtype.ext ha.symm
    rw [E,(FR a).1]
    exact (FR a).2
  have topi (x : M) (X : x∈G) : ∃ (N : Set M) (g : M→M),IsOpen N∧x∈N∧
      ContMDiffOn STModel STModel ∞ g N ∧ ∀ y : T,y.val∈N→g y.val=F y := by
    obtain ⟨l,L,rfl⟩ := X
    obtain ⟨_,N,E,No,LN,NS,⟨_,EI⟩,read⟩ := ret l (CK L)
    exact ⟨N,E.symm,No,LN,EI.mono NS,fun y Y=>(read y Y).symm⟩
  obtain ⟨Y,π,Yo,GY,PS,same⟩ :=
    H.actualS1_true_physical_log_partition_and_original_auxiliary_Exp_extend_the_same_entire_copied_return
      V O Oo VT' VS B Subtype.val R D W cover pair agree G T Gc Gsub F near topi
  have read (x : K) (X : f x∈Y) : π (f x)=x.val.point :=
    (same ⟨f x,mem_range_self x⟩ X).trans (FR x).1
  refine ⟨K,f,Y,U,π,Kc,CK,fE,?_,Yo,Uo,UE,fun x X=>GY ⟨x,X,rfl⟩,PS,read,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (i x).property
  · intro x X
    let z := f x
    have zY : z∈Y := GY ⟨x,X,rfl⟩
    obtain ⟨zC,N,E,No,zN,NE,⟨ES,EI⟩,ER⟩ := ret x (CK X)
    let A := U∩(Y∩N)
    have Ao : IsOpen A := Uo.inter (Yo.inter No)
    have zA : z∈closure A := by
      apply mem_closure_iff_nhds.mpr
      intro B BN
      obtain ⟨y,Y',YU⟩ := mem_closure_iff_nhds.mp zC (B∩(Y∩N))
        (inter_mem BN ((Yo.inter No).mem_nhds ⟨zY,zN⟩))
      exact ⟨y,Y'.1,YU,Y'.2⟩
    have AE : EqOn π E.symm A := by
      intro y Y'
      have yt : y∈T := by
        have B : y∈U := Y'.1
        rw [UE] at B
        obtain ⟨l,L,E⟩ := B
        exact ⟨l,E⟩
      let b : T := ⟨y,yt⟩
      exact (same b Y'.2.1).trans (ER b Y'.2.2)
    have rz : E.symm z=x.val.point :=
      (ER ⟨z,mem_range_self x⟩ zN).symm.trans (FR x).1
    have qS : E.symm z∈(extChartAt STModel x.val.point).source := by
      rw [rz]
      exact mem_extChartAt_source _
    exact (actualS1_smooth_physical_extension_preserves_the_same_closed_return_value_and_native_inverse_jet
      π E.symm Y A Yo Ao (fun _ X'=>X'.2.1) PS EI ES AE z zY (NE zN) zA z x.val.point
      (mem_extChartAt_source _) qS).2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_original_compact_labelled_cut_constructs_its_true_thickened_physical_projection
