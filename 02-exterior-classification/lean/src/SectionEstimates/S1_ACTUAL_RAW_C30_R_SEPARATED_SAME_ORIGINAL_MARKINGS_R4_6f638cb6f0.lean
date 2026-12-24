import TOD4_TOD5_S1_ACTUAL_RAW_C30R_COMPACT_SEPARATED_CUT_OWNS_ONE_SMOOTH_THICKENED_PHYSICAL_PROJECTION_WITH_TRUE_INVERTIBLE_JETS_R4
import TOD4_TOD5_S1_ACTUAL_ACTUAL_NATIVE_INVERTIBLE_JET_OF_THE_THICKENED_PROJECTION_PAYS_A_REAL_PHYSICAL_LOCAL_INVERSE

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- Final original thickening receipt for the compact label set:
the actual copy sits in the same open physical exterior, the
projection reads the original marking, and actual local projection
charts all read that one smooth projection. The exterior open
part of the copy remains the chosen original labelled interior. -/
theorem ClassificationInput.actualS1_raw_same_original_compact_cut_constructs_the_actual_thickening_local_projections
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let I : Set L := {x | x.point∈H.outside}
    ∀ C : Set L,IsCompact C→
      ∃ (K : Set L) (f : K→M) (Y U : Set M) (π : M→M),
        IsCompact K∧C⊆interior K∧IsClosedEmbedding f ∧ range f⊆H.outside ∧
        IsOpen Y∧IsOpen U∧U=f '' (Subtype.val ⁻¹' (interior K∩I)) ∧
        (∀ x : K,x.val∈C→f x∈Y)∧ ContMDiffOn STModel STModel ∞ π Y ∧
        (∀ x : K,f x∈Y→π (f x)=x.val.point) ∧
        ∀ x : K,x.val∈C→
          ∃ E : OpenPartialHomeomorph M M,f x∈E.source∧E.source⊆Y∧EqOn π E E.source := by
  intro L I C Cc
  obtain ⟨K,f,Y,U,π,Kc,CK,fE,FD,Yo,Uo,UE,CY,PS,read,jet⟩ :=
    H.actualS1_raw_original_compact_labelled_cut_constructs_its_true_thickened_physical_projection C Cc
  refine ⟨K,f,Y,U,π,Kc,CK,fE,FD,Yo,Uo,UE,CY,PS,read,fun x X=>?_⟩
  have zY : f x∈Y := CY x X
  have zQ : π (f x)∈(extChartAt STModel x.val.point).source := by
    rw [read x zY]
    exact mem_extChartAt_source _
  obtain ⟨L,D⟩ := jet x X
  exact actualS1_true_native_jet_gives_a_genuine_local_physical_projection_inverse π Y Yo PS
    (f x) x.val.point (f x) zY (mem_extChartAt_source _) zQ L D

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_same_original_compact_cut_constructs_the_actual_thickening_local_projections
