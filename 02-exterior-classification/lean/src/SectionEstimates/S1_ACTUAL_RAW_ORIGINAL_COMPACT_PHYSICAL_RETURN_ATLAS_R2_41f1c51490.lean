import TOD4_TOD5_S1_ACTUAL_ORIGINAL_LABEL_INTERIOR_IS_DENSE_AND_ITS_TRUE_OPEN_WINDOWS_PROJECT_OPEN_R4
import TOD4_TOD5_S1_ACTUAL_ONE_INWARD_COMPACT_COPY_PRESERVES_ANY_TRUE_LOCAL_INVERSE_REGULARITY_RECEIPT
import TOD4_TOD5_S1_ACTUAL_SAME_FINITE_ORIGINAL_INWARD_ROOMS_CONSTRUCT_ONE_JOINT_CLOCK_AND_ALL_EARLY_EMBEDDINGS_R3
import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_INWARD_MOTION_CLOCK_PAYS_ALL_OPEN_DIAGONAL_CONSTRAINTS_ON_THE_COMPACT_LABEL_CARRIER
import TOD4_TOD5_S1_ACTUAL_RAW_COMPACT_INWARD_ROOMS_NOW_HAVE_GENUINE_AMBIENT_RETURN_DIFFEO_AT_EVERY_POSITIVE_CLOCK_R3
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_COMPACT_LABELS_SUPPLY_ONE_PHYSICAL_SMOOTH_STRICTLY_INWARD_FIELD_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3600000 in
/-- Raw compact-copy receipt for the separated thickening. The
one smooth strictly inward physical field and one common positive
clock construct the embedded labelled copy inside any prescribed
open physical pair condition at the original diagonal. On the copied open
exterior the unthickened projection returns to the actual original
exterior. Around each point copied from inside the carrier, the
same closed-side return has a genuine smooth ambient local inverse
flow representative, and the copied open exterior approaches it. -/
theorem ClassificationInput.actualS1_raw_compact_labels_choose_inward_copy_inside_any_open_physical_diagonal_with_a_full_return_atlas
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let I : Set L := {l | l.point∈H.outside}
    ∀ (K : Set L) (_Kc : IsCompact K) (D : Set (M×M)),IsOpen D→
      (∀ x∈K,(x.point,x.point)∈D)→
      ∃ i : K→H.outside,
        let f : K→M := Subtype.val∘i
        ∃ (U : Set M) (F : range f→M),
          IsClosedEmbedding f∧IsOpen U∧U⊆H.outside∧U=f '' (Subtype.val ⁻¹' (interior K∩I)) ∧
          (∀ x : K,F ⟨f x,mem_range_self x⟩=x.val.point ∧ (f x,x.val.point)∈D) ∧
          ∀ x : K,x.val∈interior K→
            f x∈closure U ∧ ∃ (V : Set M) (E : OpenPartialHomeomorph M M),
              IsOpen V∧f x∈V∧V⊆E.target∧(ContMDiffOn STModel STModel ∞ E E.source ∧ ContMDiffOn STModel STModel ∞ E.symm E.target)∧
              ∀ y : range f,y.val∈V→F y=E.symm y.val := by
  classical
  intro L I K Kc D Do DK
  obtain ⟨O,v,Oo,KO,smooth,inward⟩ :=
    H.actualS1_original_compact_label_carrier_has_one_true_smooth_covariant_inward_field K Kc
  have rooms (l : K) : Nonempty (ActualS1CompactInwardReturnRoom H O v l.val) := by
    let R := Classical.choice (H.actualS1_every_label_has_its_own_actual_persistent_inward_native_room l.val)
    exact H.actualS1_actual_inward_field_produces_compact_original_rooms_with_ambient_return_extensions
      O Oo v l.val (KO l.property) R
      (smooth l.val (KO l.property) l.val.point (mem_extChartAt_source _))
      (fun y Y j Z=>inward y Y.1 l.val R Y.2 j Z)
  let R (l : K) := Classical.choice (rooms l)
  have smooth₁ (x : L) (X : x∈O) (p : M) (P : x.point∈(extChartAt STModel p).source) :
      ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ 1 A (extChartAt STModel p x.point)∧
        (fun y : L=>chartForward p y.point (v y))=ᶠ[𝓝 x](fun y : L=>A (extChartAt STModel p y.point)) := by
    obtain ⟨A,W,Wo,Z,AS,E⟩ := smooth x X p P
    exact ⟨A,(AS.contDiffAt (Wo.mem_nhds Z)).of_le (by norm_num),E⟩
  obtain ⟨r,r0,J,B,b,bc,cov,init,early,read⟩ :=
    H.actualS1_same_original_finite_inward_rooms_construct_joint_motion_and_all_positive_early_copies
      O K v Kc (fun l=>(R l).launch) smooth₁
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  obtain ⟨δ,δ0,δr,diag⟩ := actualS1_true_compact_inward_motion_keeps_every_given_open_diagonal_room_for_one_uniform_clock
    (Subtype.val : K→L) continuous_subtype_val (fun x : L=>x.point)
    OriginalExteriorSideGerm.point_continuous r r0 b bc init D Do (fun x=>DK x.val x.property)
  let t : Icc (0:ℝ) r := ⟨δ,δ0.le,δr⟩
  obtain ⟨inside,fE⟩ := early t δ0
  let i (x : K) : H.outside := ⟨(b (x,t)).point,inside x⟩
  let f : K→M := Subtype.val∘i
  let regular (E : OpenPartialHomeomorph M M) :=
    ContMDiffOn STModel STModel ∞ E E.source ∧ ContMDiffOn STModel STModel ∞ E.symm E.target
  have chart (x : K) (_X : x.val∈interior K) :
      ∃ (N : Set L) (E : OpenPartialHomeomorph M M),
        IsOpen N∧x.val∈N∧regular E∧
        ∀ y : K,y.val∈N→y.val.point∈E.source∧E y.val.point=f y := by
    obtain ⟨l,C⟩ := mem_iUnion.mp (cov x.property)
    obtain ⟨L',xN⟩ := mem_iUnion.mp C
    let N := interior (R l).launch.K
    obtain ⟨E,EF,EI,ER⟩ := (R l).native δ ⟨δ0,δr.trans (B l L').le⟩
    refine ⟨N,E,isOpen_interior,xN,⟨EF,EI⟩,fun y Y=>?_⟩
    have A := ER (⟨y.val,interior_subset Y⟩ : (R l).launch.K)
    exact ⟨A.1,A.2.trans (congrArg OriginalExteriorSideGerm.point (read l L' y Y t)).symm⟩
  have key := H.actualS1_original_label_interior_dense_and_true_open_parts_project_open
  obtain ⟨U,F,Uo,UE,FR,TR⟩ :=
    actualS1_same_compact_copy_preserves_the_local_return_chart_regularity_receipt
      (fun x : L=>x.point) I K key.1 key.2 f fE.isEmbedding regular chart
  refine ⟨i,U,F,fE,Uo,?_,UE,fun x=>⟨FR x,diag x t le_rfl⟩,TR⟩
  rw [UE]
  rintro _ ⟨x,_,rfl⟩
  exact (i x).property

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_raw_compact_labels_choose_inward_copy_inside_any_open_physical_diagonal_with_a_full_return_atlas
