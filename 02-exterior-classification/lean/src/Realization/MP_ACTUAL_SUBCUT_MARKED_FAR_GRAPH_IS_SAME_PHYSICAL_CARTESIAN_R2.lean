import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_CUT_WITH_ALL_PHYSICAL_PROPERTIES_R5
import TOD2_REALIZATION_MP_ACTUAL_FAR_MARKING_ON_SAME_WHOLE_CUT_R2
import TOD2_REALIZATION_ACTUAL_FAR_OPEN_CUT_ORIGINAL_END_ASSEMBLY_R3
import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_HARMONIC_FAR_JETS_R5

/-! The chosen Euclidean AF chart of the genuine MP hypersurface is
exactly its physical zero Cartesian time copy in the one original
punctured manifold, once the common cutoff ball is passed. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1540000
variable {k:ℕ}

theorem OriginalMPFiniteCutData.original_MP_far_graph_is_same_time_zero_for_all_real_labels
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (x₀:P.mpActualEuclideanCutOpen) :
    let e:=B.transitions P
    let f:=exteriorIncl e
    let q:=D.nativeCutGraphOnSameSpatial P B 0∘P.mpActualEuclideanCutSourceEquivalence.symm
    ∃R≥max 1 P.mpActualEuclideanTailThreshold,
      (∀i:Fin k,‖(WithLp.toLp 2 (P.center i):SpaceModel)‖≤R)∧
      ∃(xy:∀x:SpaceModel,R<‖x‖→∀i,WithLp.ofLp x≠P.center i)
        (Q:∀x:SpaceModel,R<‖x‖→x∈P.mpActualEuclideanCutOpen),
        ∀x:SpaceModel,∀X:R<‖x‖,
          (f∘q∘originalSameFarCutChart P.mpActualEuclideanCutOpen R Q x₀) x=
            f (P.mpActualOriginalNativeCartesianStationaryProduct (0,⟨WithLp.ofLp x,xy x X⟩)) := by
  intro e f q
  obtain ⟨R₀,_,C,F⟩:=mp_actual_far_marking_lies_in_its_same_original_spacelike_clock_level P B D (f (q x₀))
  let R:=max R₀ (max 1 P.mpActualEuclideanTailThreshold)
  have C₀ (i:Fin k):‖(WithLp.toLp 2 (P.center i):SpaceModel)‖≤R:=(C i).trans (le_max_left _ _)
  have xy (x:SpaceModel) (X:R<‖x‖) (i:Fin k):WithLp.ofLp x≠P.center i:=by
    intro H
    have y : x=(WithLp.toLp 2 (P.center i):SpaceModel):=
      congrArg (fun t:Spatial=>(WithLp.toLp 2 t:SpaceModel)) H
    exact (not_lt_of_ge (y.symm ▸ C₀ i)) X
  have Q (x:SpaceModel) (X:R<‖x‖):x∈P.mpActualEuclideanCutOpen:=by
    intro i I
    exact xy x X i (congrArg (fun y:SpaceModel=>WithLp.ofLp y) I)
  refine ⟨R,le_max_right _ _,C₀,xy,Q,?_⟩
  intro x X
  let xn:P.Exterior:=⟨WithLp.ofLp x,xy x X⟩
  let w:=P.mpActualOriginalNativeCartesianStationaryProduct (0,xn)
  have M:f w∈f '' {z:P.actualMPExteriorOpen|D.nativeClock P B z=0}:=by
    have a := F x ((le_max_left R₀ (max 1 P.mpActualEuclideanTailThreshold)).trans_lt X)
    rwa [P.mp_actual_original_far_cut_map_reads_marked_physical_point B (f (q x₀)) x (xy x X)] at a
  obtain ⟨z,Z,E⟩:=M
  have z0:z=w:=(original_exterior_openEmbedding e).injective E
  have cw:D.nativeClock P B w=0:=z0 ▸ Z
  have fr:originalSameFarCutChart P.mpActualEuclideanCutOpen R Q x₀ x=⟨x,Q x X⟩:=dite_eq_left X
  have n:P.mpActualEuclideanCutSourceEquivalence.symm ⟨x,Q x X⟩=xn:=Subtype.ext rfl
  change f (q (originalSameFarCutChart P.mpActualEuclideanCutOpen R Q x₀ x))=f w
  rw [fr]
  apply congrArg f
  change D.nativeCutGraphOnSameSpatial P B 0 (P.mpActualEuclideanCutSourceEquivalence.symm ⟨x,Q x X⟩)=w
  rw [n]
  unfold OriginalMPFiniteCutData.nativeCutGraphOnSameSpatial OriginalMPFiniteCutData.nativeCutHeightOnSameSpatial
  change P.mpActualOriginalNativeCartesianStationaryProduct (0-D.nativeClock P B w,xn)=w
  rw [cw,sub_zero]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.original_MP_far_graph_is_same_time_zero_for_all_real_labels
