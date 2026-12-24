import C30RSeatEndsTheActualPartlyMissingBoundaryOfTheOriginalSignedDegreeSectionOwnsItsTwoCompletedArmsAndAUniformLorentzNormalSquareOverTheEntireInvariantMiddle
import C30RSeatEndsBothCompletedArmsOfTheTrueOriginalPartlyMissingSectionPayTheirPositiveMaterialNormalTransitionsOnEveryOverlapForAnyOriginalObserverGaugeR4
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- Both completed arms are produced by the original R20 section. On every
attained angular overlap their own chosen signed continuation has the actual
positive reciprocal transition to the original material normal exponential.
The two-sided compact middle square and the signed branch ownership are
carried through, without choosing a new original section. -/
theorem the_original_partly_missing_component_itself_supplies_its_compact_material_middle_and_both_positively_matching_normal_exponentials_in_the_same_registered_cover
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
                ∃inv:∀s y,y∈V up→P s y∈V up,ActualPositiveRegisteredCompletedPhysicalArm R P k U b up (V up) inv T a B :=by
  classical
  obtain ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,components⟩:=
    the_actual_partly_missing_original_degree_section_itself_supplies_both_completed_arms_and_its_uniform_physical_joint_normal_square_on_an_invariant_open_cover H core z₀
  refine ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,?_⟩
  intro c present missing
  obtain ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrigin,K,V,cover,ex,disK,disV,mid,sides⟩:=components c present missing
  refine ⟨T,a,κ,tp,gt,kp,kr,price,whole,atOrigin,K,V,cover,ex,disK,disV,mid,?_⟩
  intro up
  obtain ⟨kc,kv,vo,vc,sgn,inv,arm⟩:=sides up
  refine ⟨kc,kv,vo,vc,sgn,inv,?_⟩
  apply each_returning_original_arm_of_the_actual_R20_section_produces_the_positive_normal_transition_on_all_of_its_registered_material_overlaps_in_any_gauge_of_the_same_origin R P k U b up (V up) inv T a tp gt B dyn uo vo (fun v=>(origin v (b v)).2 rfl) sgn _ arm
  intro v hv
  obtain ⟨fix,axes⟩:=atOrigin v (vc hv)
  refine ⟨fix,?_⟩
  intro u pos
  exact ⟨(axes u pos).1,(axes u pos).2.1⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_partly_missing_component_itself_supplies_its_compact_material_middle_and_both_positively_matching_normal_exponentials_in_the_same_registered_cover
