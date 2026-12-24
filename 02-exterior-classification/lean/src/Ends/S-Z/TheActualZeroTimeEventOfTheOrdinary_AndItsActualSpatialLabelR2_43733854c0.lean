import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
import C30RSeatEndsTheOneCountedOrdinaryPositiveGravityEndHasItsOwnTrueTwoAxisGaussianWriterWithTheActualPhysicalStationaryMotionAndOriginalAngularScreenBeforeItsErnstDeformationR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open TopologicalSpace Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


theorem the_positive_ordinary_terminal_clock_has_its_exact_source_point_at_the_fixed_square_root_ratio_in_every_actual_gaussian_arm
 [ChartedSpace Ω C](J:ℝ→ℝ×C→M)(κ:ℝ)(kp:0<κ)(i y:C)(hy:y∈(chartAt Ω i).source)(s:ℝ):
 let μ:=Real.sqrt (κ/2)
 let v:=μ • eAxis 0+μ⁻¹ • eAxis 1
 let p:=c30rTod5LiftArmScreen ((chartAt Ω i) y)+Real.exp (-s) • v
 0<p 0 ∧ 0<p 1 ∧ actualArmSpacetimeRead J κ i p=J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y):=by
 intro μ v p
 have μp:0<μ:=Real.sqrt_pos.mpr (half_pos kp)
 have p0:p 0=Real.exp (-s)*μ:=by simp [p,v,c30rTod5LiftArmScreen,eAxis]
 have p1:p 1=Real.exp (-s)*μ⁻¹:=by simp [p,v,c30rTod5LiftArmScreen,eAxis]
 have py:(p 2,p 3)=(chartAt Ω i) y:=by ext <;> simp [p,v,c30rTod5LiftArmScreen,eAxis]
 refine ⟨p0.symm ▸ mul_pos (Real.exp_pos _) μp,p1.symm ▸ mul_pos (Real.exp_pos _) (inv_pos.mpr μp),?_⟩
 change J (κ*p 0*p 1/2) (Real.log (p 0)/κ,(chartAt Ω i).symm (p 2,p 3))=_
 rw [p0,p1,py,(chartAt Ω i).left_inv hy]
 have radius:κ*(Real.exp (-s)*μ)*(Real.exp (-s)*μ⁻¹)/2=κ/2*Real.exp (-s)^2:=by field_simp [μp.ne']
 have clock:Real.log (Real.exp (-s)*μ)/κ= -((2*s-Real.log (κ/2))/(2*κ)):=by
   rw [Real.log_mul (Real.exp_pos _).ne' μp.ne',Real.log_exp,show Real.log μ=Real.log (κ/2)/2 from Real.log_sqrt (le_of_lt (half_pos kp))]
   ring
 rw [radius,clock]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_ordinary_terminal_clock_has_its_exact_source_point_at_the_fixed_square_root_ratio_in_every_actual_gaussian_arm
