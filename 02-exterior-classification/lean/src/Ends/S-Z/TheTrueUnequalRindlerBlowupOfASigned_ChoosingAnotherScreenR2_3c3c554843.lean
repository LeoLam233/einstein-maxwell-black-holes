import C30RSeatEndsTheTrueMovingTwoAxisComparisonCapEqualsItsActualSignedNormalAndAngularBlocksOnTheFullOpenReceivingRatioGerm
import C30RSeatEndsTheActualAxisOfEveryFullOrPartlyMissingReceivingRindlerRoomCarriesItsOwnSmoothPositiveRadialWeightAndFullPositiveCanonicalAngularBlockForThePhysicalPowerBarrierR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Tod4
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

/-- Evaluate the actual angular and two normal Jacobian, even when the two
positive Gaussian normalization ratios do not agree.  All two-by-two and
four-by-four statements refer to the same original axis matrix. -/
theorem the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen
 (m:Mat)(h:ℝ)(B:Bil)(hp:0<h)(sy:∀v w:Ω,B v w=B w v)(po:∀v:Ω,v≠0→0<B v v)
 (read:∀k j:Ix4, m k j = h/2*(eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)+B (eAxis k 2,eAxis k 3) (eAxis j 2,eAxis j 3)):
 0<m 0 1 ∧ 0<(actualRindlerAngularBlock m).det ∧ (actualRindlerAngularBlock m).transpose=actualRindlerAngularBlock m ∧
 ∀μ ν κ:ℝ,∀w:E, let ψ:=actualTwoRatioRindlerShape μ ν κ
 let J:=normalizedRindlerShapeJacobian ψ w
 J.transpose*m*J=c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*m 0 1) (κ*w 1) (actualRindlerAngularBlock m) 0:=by
 let e₀:Ω:=(1,0)
 let e₁:Ω:=(0,1)
 have zz:((0,0):Ω)=0:=rfl
 have top:m 0 1=h/2:=by rw [read];simp [eAxis,zz]
 have mat:actualRindlerAngularBlock m=!![B e₀ e₀,B e₀ e₁;B e₁ e₀,B e₁ e₁]:=by
   ext i j;fin_cases i <;>fin_cases j <;>simp [actualRindlerAngularBlock,read,eAxis,e₀,e₁]
 refine ⟨top ▸ half_pos hp,?_,?_,?_⟩
 · rw [mat,Matrix.det_fin_two];exact c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant B sy po
 · rw [mat];ext i j;fin_cases i <;>fin_cases j <;>first | rfl | exact sy _ _
 · intro μ ν κ w ψ J
   let G:Bil:=h⁻¹ • B
   let C₀:ℝ→Ω→Mat:=fun (_:ℝ)(_x:Ω)(k j:Ix4)=>h*((eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)/2+G (eAxis k 2,eAxis k 3) (eAxis j 2,eAxis j 3))
   have eq:∀x:Ω,m=C₀ 0 x:=by
     intro x;ext k j;rw [read]
     let u:ℝ:=eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0
     let v:ℝ:=B (eAxis k 2,eAxis k 3) (eAxis j 2,eAxis j 3)
     change h/2*u+v=h*(u/2+h⁻¹*v)
     field_simp [hp.ne'] <;>ring
   have res:=on_the_same_open_angular_ratio_germ_the_physical_canonical_two_normal_cap_equals_the_actual_radial_and_angular_blocks_of_its_own_signed_axis
      (fun _ _=>h) (fun _ _=>G) (fun _ _=>m) univ isOpen_univ 0 μ ν κ 0 0 w (fun x _=>eq x) (mem_univ _)
   have res₀:=res.self_of_nhds
   change J.transpose*(C₀ 0 (0+(0:ℝ) • (axisRead 2 w,axisRead 3 w)))*J=_ at res₀
   simpa only [←eq] using res₀
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen
