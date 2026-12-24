import C30RSeatEndsActualCornerAction
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_SEPARATED_CORNER_LABEL_HAS_THE_FULL_SMOOTH_TWO_NORMAL_EXPONENTIAL_GERM_OF_ITS_OWN_TWO_FOOT_FIELDS_WITH_A_REAL_INVERSE_FOR_BOTH_SIGNED_AXES_AND_ALL_ANGULAR_COORDINATES_R7
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
def RegularTwoNormalCornerMap {H:ClassificationInput (M:=M) (S:=S)} {l:ActualS1OriginalLabel H}
    (A:H.ActualDoubleAxisMark l) : Prop :=
    let p:=l.point;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let E:=ℝ×ℝ×Y
    let Q:=A.room.actualAngularLipImmersion
    let k:=fun b:Bool=>fun y:Y=>fderiv ℝ (e∘(A.foot b).flow) (y,0) ((0,1):Y×ℝ)
    ∀ᶠ y:Y in 𝓝 0,∀ a b:Y→ℝ,ContDiffAt ℝ ∞ a y→ContDiffAt ℝ ∞ b y→0<a y→0<b y→
      let z:E:=(0,0,y)
      let Z:=fun w:E=>Q w.2.2
      let v:=fun w:E=>chartBackward p (Z w) (w.1 • (a w.2.2 • k true w.2.2)+w.2.1 • (b w.2.2 • k false w.2.2))
      let F:=fun w:E=>H.actualExpBase (Z w,v w)
      let f:=e ∘ F
      F z=Q y ∧ ContDiffAt ℝ ∞ f z ∧
      (∀w:E,fderiv ℝ f z w=w.1 • (a y • k true y)+w.2.1 • (b y • k false y)+fderiv ℝ (e∘Q) y w.2.2) ∧
      (∀ᶠ w in 𝓝 z,(∃g,H.Flight 1 (Z w,v w) g) ∧ F w∈e.source) ∧
      ∃I:OpenPartialHomeomorph E SpaceTimeModel,z∈I.source ∧ e (Q y)∈I.target ∧
        (∀w,I w=f w)∧I.symm (e (Q y))=z∧ContDiffAt ℝ ∞ I.symm (e (Q y))∧
        (∀ᶠ w in 𝓝 z,I.symm (f w)=w)∧∀ᶠ x in 𝓝 (e (Q y)),f (I.symm x)=x

def PhysicalCornerStationaryActionOn {H:ClassificationInput (M:=M) (S:=S)} (Γ:Set (ActualS1OriginalLabel H))
    {l:ActualS1OriginalLabel H} (A:H.ActualDoubleAxisMark l) : Prop :=
    let D:=A.room;let X:=OriginalCornerTransversePlane D.axis;let I:=𝓘(ℝ,X×ℝ)
      ∃(G:D.ActualPhysicalFootChart true A.side)(N:D.ActualPhysicalFootChart false A.side)(U:Set Γ)(V:Set H.originalPhysicalSeparatedDoubleSurface),
      IsOpen U ∧ IsOpen V ∧ ∃j:U≃ₜV,(∃u:U,u.val.val=l ∧ (j u).val.val=l) ∧
      let face:=fun b:Bool=>if b then H.HplusClosed else H.HminusClosed
      let k:=fun (b:Bool)(q:M)=>(q,if b then mfderiv I STModel G.flow (G.read q) ((0:X),1) else mfderiv I STModel N.flow (N.read q) ((0:X),1))
      let Ω:Set (ℝ×U):={w|H.originalDoubleKillingLabel w.1 (j w.2).val∈V}
      IsOpen Ω ∧ (∀u:U,((0:ℝ),u)∈Ω) ∧ ∃P:Ω→U,Continuous P ∧
        (∀w:Ω,(j (P w)).val=H.originalDoubleKillingLabel w.val.1 (j w.val.2).val) ∧
        (∀w:Ω,w.val.1=0→P w=w.val.2) ∧
        (∀w:Ω,∃r:Ω,r.val=(-w.val.1,P w) ∧ P r=w.val.2) ∧
        (∀v w:Ω,w.val.2=P v→∃r:Ω,r.val=(w.val.1+v.val.1,v.val.2) ∧ P r=P w) ∧
        ∀w:Ω,let s:=w.val.1;let a:=w.val.2;let z:=P w;let q₀:=a.val.val.point;let q₁:=z.val.val.point
          D.actualDoubleAngle (j z).val.val.point=D.actualDoubleAngle (H.flow.eval s (j a).val.val.point) ∧
          ∀i o:Bool,q₀∈face i→q₁∈face o→
            H.OriginalSignedCutRayOrigin i (k i q₀) (j a).val.val ∧
            H.OriginalSignedCutRayOrigin o (k o q₁) (H.actualSeparatedStationaryHomeomorph s (j a).val.val) ∧
            (i=o→H.originalSameOrientedAffineGenerator (H.stationaryPhase s (k i q₀)) (k o q₁))

/-- The stationary group phase, both positive gauges of the original
two-normal exponential and the regular maximal-face tensor traces all
belong to one physical corner mark of the same original section. -/
theorem same_actual_corner_mark_has_stationary_incidence_two_normal_chart_and_four_face_traces
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(db:l.val.point∈H.HplusClosed∩H.HminusClosed):
    ∃A:H.ActualDoubleAxisMark l.val,
      PhysicalCornerStationaryActionOn (edgeOf R.sectionSet) A ∧ RegularTwoNormalCornerMap A ∧
      A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side := by
  obtain ⟨A,action⟩:=actual_R20_corner_label_has_original_stationary_action_and_both_affine_origins R l db
  exact ⟨A,action,
    A.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges,
    A.room.the_supplied_registered_double_label_itself_carries_the_true_zero_trace_spacelike_angular_tangent_inward_side_and_four_electromagnetic_Komar_rows_of_its_regular_maximal_section_without_a_global_subset_condition_on_its_germ_representative l.val A.side A.germ A.sideRead A.orientation⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.same_actual_corner_mark_has_stationary_incidence_two_normal_chart_and_four_face_traces
