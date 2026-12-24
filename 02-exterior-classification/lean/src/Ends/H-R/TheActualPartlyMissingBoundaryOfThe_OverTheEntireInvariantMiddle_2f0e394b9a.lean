import C30RSeatEndsTheOriginalR20PartlyMissingComponentProducesItsTwoDisjointPhysicalCompletedArmsWithTheTrueSignedOriginalSpacetimeAtEveryRegisteredOverlapR9
import C30RSeatEndsTheOriginalAttainedMiddleOfThePartlyMissingComponentHasOneCompactInvariantBodyOfActualOriginsAndOneSignedPhysicalNormalSquareInItsOwnObserverGauge
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- On the very same original partly missing component, the two closures which meet absent points stay separated. The attained remainder has a uniform square of genuine spacetime exponential charts indexed by its own actual material points. -/
theorem the_actual_partly_missing_original_degree_section_itself_supplies_both_completed_arms_and_its_uniform_physical_joint_normal_square_on_an_invariant_open_cover
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃R:OriginalC30RSignedDegreeSection H,
      (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
      let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
      ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
        IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
        (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
        (∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y)) ∧
        ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,
         (c.val∩U).Nonempty→(c.val\U).Nonempty→
          ∃T a κ:ℝ,0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
            (∀y∈c.val,P T y=y) ∧
            (∀y:U,y.val∈c.val→let m:=b y;let p:=m.val.point
              H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
                H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
                H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
                2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧
            ∃K V:Bool→Set E,c.val⊆U∪(V true∪V false) ∧ c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧
              ActualSignedCompactMiddleNormalSquare R c P U b B K V ∧
              ∀up,IsCompact (K up) ∧ K up⊆V up ∧ IsOpen (V up) ∧ V up⊆c.val ∧
                (∀y∈V up,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
                ∃inv:∀s y,y∈V up→P s y∈V up,ActualRegisteredCompletedPhysicalArm R P k U b up (V up) inv T a :=by
  classical
  obtain ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,components⟩:=
    the_actual_marked_degree_one_cut_has_a_finite_missing_origin_partition_with_its_own_two_completed_physical_arms_and_the_true_original_spacetime_chart_at_every_registered_overlap H core z₀
  refine ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,?_⟩
  intro c present missing
  obtain ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrigin,K,V,cover,ex,disK,disV,sides⟩:=components c present missing
  have vst:∀i s y,y∈V i→P s y∈V i:=by
    intro i
    obtain ⟨_,_,_,_,_,v,_⟩:=sides i
    exact v
  have mid:=the_real_material_middle_between_the_two_missing_sides_carries_its_own_true_compact_invariant_origin_set_and_its_genuine_symmetric_normal_square R c P k U b dyn uo iu act B T tp whole K V ex disV (fun i=>(sides i).1) (fun i=>(sides i).2.1) (fun i=>(sides i).2.2.1) vst
  exact ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrigin,K,V,cover,ex,disK,disV,mid,sides⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_partly_missing_original_degree_section_itself_supplies_both_completed_arms_and_its_uniform_physical_joint_normal_square_on_an_invariant_open_cover
