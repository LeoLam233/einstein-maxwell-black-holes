import C30RSeatEndsTheNormalizedDensityOfTheActualChargedHorizonGivesTheGenuineRadialChangeAndItsOriginalMetricOnAllPhysicalSpacetimeTangentColumnsR4
import C30RSeatEndsOneActualDegenerateGaussianAtlasRetainsTheLiteralEightPhysicalScreenReadersAsAngularFunctionsBeforeTakingTheTrueChargedCurrent
import C30RSeatEndsTheGaussianQuadraticTimeCoefficientAndTheDriftNormOfOneGenuineDegenerateHorizonDefineOneSmoothCandidateBalanceConstantOnItsOwnEntireOriginalAngularLabel
import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3
open Set Function Filter
open scoped ContDiff Topology Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase Y

/-- Write the original near-horizon Faraday tensor itself, not a prescribed
limiting two-form, on arbitrary material time, positive radius and angular
columns. Angular-only means equality of the eight genuine scalar readings
at every radius and time; differentiating this equality retains both
electric angular slots. -/
theorem the_same_actual_original_Faraday_limit_has_its_full_electric_radial_wedge_and_original_oriented_magnetic_area_on_every_physical_coordinate_column
 {U:Set E}(A:ActualSmoothNHWrittenData U)(angular:originalHorizonDataDependOnTheSameActualAngularPlane A)
 (p u v:P)(ds:DifferentiableAt ℝ (A.ψ ∘ chargedGaussianAngleInjection) p.2.2):
 let f:=A.ψ ∘ chargedGaussianAngleInjection
 let z:=originalChargedNativePhaseVector p
 let y:=chargedGaussianAngleInjection p.2.2
 chartB A.field z (originalChargedNativePhaseVector u) (originalChargedNativePhaseVector v)=
 (f p.2.2*u.2.1+p.2.1*fderiv ℝ f p.2.2 u.2.2)*v.1-(f p.2.2*v.2.1+p.2.1*fderiv ℝ f p.2.2 v.2.2)*u.1+
 A.ζ y*chargedTrueScreenArea u.2.2 v.2.2:=by
 intro f z y
 let π:=chargedGaussianAngleProjection
 have zr:axisRead 1 z=p.2.1:=by simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have za:π z=p.2.2:=by ext <;> simp [π,z,originalChargedNativePhaseVector,chargedGaussianAngleProjection,chargedGaussianAngleInjection,axisRead,eAxis]
 have p₂:π (eAxis 2)=(1,0):=by ext <;> simp [π,chargedGaussianAngleProjection,axisRead,eAxis]
 have p₃:π (eAxis 3)=(0,1):=by ext <;> simp [π,chargedGaussianAngleProjection,axisRead,eAxis]
 have ψeq:A.ψ=f ∘ π:=funext (fun x=>(angular x).2.2.2.2.2.2.1)
 have value:A.ψ z=f p.2.2:=(congrFun ψeq z).trans (congrArg f za)
 have mag:A.ζ z=A.ζ y:=(angular z).2.2.2.2.2.2.2.trans (congrArg (fun a=>A.ζ (chargedGaussianAngleInjection a)) za)
 have dd:DifferentiableAt ℝ f (π z):=za.symm ▸ ds
 have pull:fderiv ℝ A.ψ z=(fderiv ℝ f p.2.2).comp π:=calc
  _=fderiv ℝ (f ∘ π) z:=congrArg (fun g:E→ℝ=>fderiv ℝ g z) ψeq
  _=(fderiv ℝ f (π z)).comp (fderiv ℝ π z):=fderiv_comp z dd π.differentiableAt
  _=_:=by rw [za,π.fderiv]
 have d₂:chartPartial A.ψ z 2=fderiv ℝ f p.2.2 (1,0):=by
  change fderiv ℝ A.ψ z (eAxis 2)=_;rw [pull,ContinuousLinearMap.comp_apply,p₂]
 have d₃:chartPartial A.ψ z 3=fderiv ℝ f p.2.2 (0,1):=by
  change fderiv ℝ A.ψ z (eAxis 3)=_;rw [pull,ContinuousLinearMap.comp_apply,p₃]
 let L:=fderiv ℝ f p.2.2
 have col(w:Y):L w=w.1*L (1,0)+w.2*L (0,1):=by
  have id:w=w.1 • ((1,0):Y)+w.2 • ((0,1):Y):=by ext <;> simp
  calc
   L w=L (w.1 • ((1,0):Y)+w.2 • ((0,1):Y)):=congrArg L id
   _=_:=by simp only [map_add,map_smul,smul_eq_mul]
 have leg (w:P):originalChargedNativePhaseVector w=w.1 • eAxis 0+w.2.1 • eAxis 1+(w.2.2.1 • eAxis 2+w.2.2.2 • eAxis 3):=rfl
 have M00:A.field z 0 0=0:=rfl
 have M01:A.field z 0 1=-A.ψ z:=rfl
 have M02:A.field z 0 2=-(axisRead 1 z*chartPartial A.ψ z 2):=rfl
 have M03:A.field z 0 3=-(axisRead 1 z*chartPartial A.ψ z 3):=rfl
 have M10:A.field z 1 0=A.ψ z:=rfl
 have M11:A.field z 1 1=0:=rfl
 have M12:A.field z 1 2=0:=rfl
 have M13:A.field z 1 3=0:=rfl
 have M20:A.field z 2 0=axisRead 1 z*chartPartial A.ψ z 2:=rfl
 have M21:A.field z 2 1=0:=rfl
 have M22:A.field z 2 2=0:=rfl
 have M23:A.field z 2 3=A.ζ z:=rfl
 have M30:A.field z 3 0=axisRead 1 z*chartPartial A.ψ z 3:=rfl
 have M31:A.field z 3 1=0:=rfl
 have M32:A.field z 3 2=-A.ζ z:=rfl
 have M33:A.field z 3 3=0:=rfl
 rw [leg u,leg v]
 simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,chartB_axes]
 let ψ₀:=f p.2.2;let f₂:=L (1,0);let f₃:=L (0,1)
 simp only [M00,M01,M02,M03,M10,M11,M12,M13,M20,M21,M22,M23,M30,M31,M32,M33,zr,d₂,d₃,value,mag]
 change _=(ψ₀*u.2.1+p.2.1*L u.2.2)*v.1-(ψ₀*v.2.1+p.2.1*L v.2.2)*u.1+A.ζ y*chargedTrueScreenArea u.2.2 v.2.2
 rw [col u.2.2,col v.2.2]
 simp only [ψ₀,L,chargedTrueScreenArea]
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_original_Faraday_limit_has_its_full_electric_radial_wedge_and_original_oriented_magnetic_area_on_every_physical_coordinate_column
