import C30RSeatEndsTheTrueSimultaneousNormalExponentialOfOneCompletedEndRespectsItsTwoActualFacesAtAllAspectRatiosAndIsTheOriginalFlightWhereTheCornerIsAttainedR3
import C30RSeatEndsAtEachActuallyRegisteredCornerBothMaterialFieldsAndAllTheirDerivativesAgreeWithTheCompletedArmOnItsWholeClosedPhysicalQuadrantR4
import C30RSeatEndsARealPeriodicHalfWhoseAffineOriginIsMissingHasOneNonsingularTwoAxisSmoothExtensionOfItsActualMetricAndFaradayFieldAgreesOnEveryPhysicalPositiveQuadrantR8
open Set Filter Function Topology TopologicalSpace Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => (ℝ×Ω)
local notation "IΩ" => 𝓘(ℝ,Ω)
local notation "I₀" => 𝓘(ℝ,E₀)


/-- This germ is present only at an attained origin.  Its exponential is
the joint two-normal flight of the SAME completed metric, and its entire
positive image consists of the actual events of the already chosen old J. -/
def ActualJointNormalMaterialGerm {H:ClassificationInput (M:=M) (S:=S)}
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(m:M)(G:Cov2)(O:Set SpaceTimeModel):Prop:=
  let c:=chartAt Ω y;let b:=c y
  let p:=b.1 • eAxis 2+b.2 • eAxis 3
  let η:=fun z:SpaceTimeModel=>(z 1,z 0,z 2,z 3)
  ∃j:ℝ×E₀→M,ActualPhysicalOverlapWrittenBy J κ y m j ∧ (j∘η) p=m ∧
    ∃V:Set SpaceTimeModel,IsOpen V ∧ p∈V ∧ V⊆O ∧
      ∃A:ActualChartIVP G V p,∃e:OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel,
        (∀x,e x=A.exp (actualCornerFootPart x,actualCornerTwoNormalPart x)) ∧
        e p=p ∧ p∈e.source ∧ p∈e.target ∧ ContDiffAt ℝ ∞ e.symm p ∧
        ∀ᶠ x in 𝓝 p,0<x 0→0<x 1→
          0<(e x) 0 ∧ 0<(e x) 1 ∧
          H.actualExpBase ((j∘η) (actualCornerFootPart x),
            mfderiv STModel STModel (j∘η) (actualCornerFootPart x) (actualCornerTwoNormalPart x))=
              (j∘η) (e x) ∧
          (j∘η) (e x)=J (κ*(e x) 0*(e x) 1/2) (Real.log ((e x) 0)/κ,c.symm ((e x) 2,(e x) 3))

private theorem registeredNativeBilinear (B:MetricField M)(Y:SpaceTimeModel→M)(z u v:SpaceTimeModel):
    chartB (restMassActualNativeSpacetimeTensorPull Y B) z u v=
      B (Y z) (mfderiv NativeSpaceTimeModel STModel Y z u) (mfderiv NativeSpaceTimeModel STModel Y z v):=by
  let D:SpaceTimeModel→L[ℝ]TVec (Y z):=mfderiv NativeSpaceTimeModel STModel Y z
  change _=B (Y z) (D u) (D v)
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,chartB_axes]
  rfl

theorem the_registered_completed_chart_has_its_original_joint_normal_exponential_at_the_same_actual_mark
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ T:ℝ)(y:C)(m:M)(G:Cov2)(O:Set SpaceTimeModel)
    (op:IsOpen O)(center:(chartAt Ω y y).1 • eAxis 2+(chartAt Ω y y).2 • eAxis 3∈O)
    (phys:ActualPhysicalOverlapOfTheSameCompletedWedge J κ y m)
    (gs:∀a b,ContDiffOn ℝ ∞ (fun z=>G z a b) O)(det:∀z∈O,(G z).det<0)
    (form:ActualRegisteredNormalFormOfTheCompletedArm κ T G O)
    (written:let c:=chartAt Ω y
             let k:=fun z:SpaceTimeModel=>J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))
             ∀z∈O,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull k H.g z):
    ActualJointNormalMaterialGerm (H:=H) J κ y m G O:=by
  classical
  obtain ⟨f,h,γ,gEq,cf,ch,sy⟩:=form
  subst G
  obtain ⟨j,hj⟩:=phys
  have keep:=hj
  obtain ⟨atZero,⟨S₀,os,zo,reg,agree⟩,_⟩:=keep
  let c:=chartAt Ω y
  let b:=c y
  let p:=b.1 • eAxis 2+b.2 • eAxis 3
  let η:=fun z:SpaceTimeModel=>(z 1,z 0,z 2,z 3)
  let k:=fun z:SpaceTimeModel=>J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))
  let i:=j∘η
  let V:=O∩η ⁻¹' S₀
  have eta:ContDiff ℝ ∞ η:=by dsimp [η];fun_prop
  have p0:η p=((0:ℝ),0,b):=by ext <;> simp [η,p,eAxis]
  have ip:i p=m:=(congrArg j p0).trans atZero
  have ov:IsOpen V:=op.inter (os.preimage eta.continuous)
  have pS:η p∈S₀:=p0.symm ▸ zo
  have pv:p∈V:=⟨center,pS⟩
  have smoothI:ContMDiffOn STModel STModel ∞ i V:=by
    intro z hz
    have dη:ContMDiffAt NativeSpaceTimeModel 𝓘(ℝ,ℝ×E₀) ∞ η z:=contMDiffAt_iff_contDiffAt.mpr eta.contDiffAt
    exact ((reg (η z) hz.2).2.comp z dη).contMDiffWithinAt
  have pos(z:SpaceTimeModel)(hz:z∈V)(za:0<z 0):i z=k z:=agree (η z) hz.2 za
  have pair(z:SpaceTimeModel)(hz:z∈V∩{z:SpaceTimeModel|0<axisRead 0 z∧0<axisRead 1 z})(u v:SpaceTimeModel):
      H.g (i z) (mfderiv STModel STModel i z u) (mfderiv STModel STModel i z v)=
        chartB (gncActualCompletedMetricMatrix κ T f h γ) z u v:=by
    have eq:i=ᶠ[𝓝 z]k:=by
      filter_upwards [ov.mem_nhds hz.1,(isOpen_lt continuous_const (axisRead 0).continuous).mem_nhds hz.2.1] with x hx xa
      exact pos x hx xa
    have eqd:=eq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel)
    have mat:(gncActualCompletedMetricMatrix κ T f h γ) z=restMassActualNativeSpacetimeTensorPull k H.g z:=written z hz.1.1 hz.2.1 hz.2.2
    calc
      _=H.g (k z) (mfderiv NativeSpaceTimeModel STModel k z u) (mfderiv NativeSpaceTimeModel STModel k z v):=by
        change H.g (i z) (mfderiv NativeSpaceTimeModel STModel i z u) (mfderiv NativeSpaceTimeModel STModel i z v)=_
        rw [eqd,eq.self_of_nhds]
        rfl
      _=chartB (restMassActualNativeSpacetimeTensorPull k H.g) z u v:=(registeredNativeBilinear H.g k z u v).symm
      _=chartB (gncActualCompletedMetricMatrix κ T f h γ) z u v:=by simp only [chartB_eval,mat]
  obtain ⟨A,e,curve,ep,src,tgt,dinv,flight⟩:=
    the_material_overlap_reads_the_same_simultaneous_normal_flight_in_the_original_spacetime_on_the_full_positive_quadrant
      H i κ T f h γ V ov p pv (by simp [p,axisRead,eAxis]) (by simp [p,axisRead,eAxis])
      (fun z hz=>(cf.contDiffAt (op.mem_nhds hz.1)).differentiableAt (by simp))
      (fun a z hz=>((ch a).contDiffAt (op.mem_nhds hz.1)).differentiableAt (by simp)) smoothI
      (fun a b=>(gs a b).mono inter_subset_left) (fun z hz=>det z hz.1) sy pair
  refine ⟨j,hj,ip,V,ov,pv,inter_subset_left,A,e,curve,ep,src,tgt,dinv,?_⟩
  have near:∀ᶠ x in 𝓝 p,e x∈V:=(e.continuousAt src).eventually (ep.symm ▸ ov.mem_nhds pv)
  filter_upwards [near,flight] with x ex fx
  intro xa xb
  obtain ⟨⟨ea,eb⟩,physExp⟩:=fx xa xb
  exact ⟨ea,eb,physExp,pos (e x) ex ea⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_registered_completed_chart_has_its_original_joint_normal_exponential_at_the_same_actual_mark
