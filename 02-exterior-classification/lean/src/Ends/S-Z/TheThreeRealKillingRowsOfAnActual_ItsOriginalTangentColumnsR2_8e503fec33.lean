import C30RSeatEndsTheIntrinsicAngularVorticityAndNativeFieldComponentsOnTheSameZeroSectionAreTheTrueTwoScreenRowsOfTheFourDimensionalGaussianR3
import C30RSeatEndsTheNormalizedDensityOfTheActualChargedHorizonGivesTheGenuineRadialChangeAndItsOriginalMetricOnAllPhysicalSpacetimeTangentColumnsR4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "Y" => (ℝ×ℝ)
local notation "B" => (Y→L[ℝ]Y→L[ℝ]ℝ)

def nativeOriginalMaterialCoordinate (k:Fin 2):Y→L[ℝ]ℝ:=if k=0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The finite physical Killing rows are sufficient on arbitrary tangent
columns. All derivative slots in this statement are the actual Frechet
derivatives of the very same written screen and angular drift. -/
theorem the_native_frechet_metric_transport_of_the_same_actual_material_field_is_zero_on_all_angular_columns_from_its_original_coordinate_Killing_rows
 (G:Y→B)(V:Y→Y)(y:Y)(dg:DifferentiableAt ℝ G y)(dv:DifferentiableAt ℝ V y):
 let e:=trueChargedAngularBasis;let p:=nativeOriginalMaterialCoordinate
 let dG:=fun k i j=>fderiv ℝ (fun t=>G t (e i) (e j)) y (e k)
 let dV:=fun i k=>fderiv ℝ (p k ∘ V) y (e i)
 (∀ i j,(∑k:Fin 2,p k (V y)*dG k i j)+(∑k:Fin 2,G y (e k) (e j)*dV i k)+(∑k:Fin 2,G y (e i) (e k)*dV j k)=0)→
 ∀u w:Y,fderiv ℝ G y (V y) u w+G y (fderiv ℝ V y u) w+G y u (fderiv ℝ V y w)=0:=by
 intro e p dG dV rows
 let D:=fderiv ℝ G y;let J:=fderiv ℝ V y
 have dx(k i j:Fin 2):D (e k) (e i) (e j)=dG k i j:=by
   have gg:=((dg.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=y) (c:=e i))).clm_apply (hasFDerivAt_const (x:=y) (c:=e j))).fderiv
   change _=fderiv ℝ (fun t=>G t (e i) (e j)) y (e k)
   rw [gg]
   simp [D]
 have dw(i k:Fin 2):p k (J (e i))=dV i k:=by
   change _=fderiv ℝ (p k ∘ V) y (e i)
   rw [((p k).hasFDerivAt.comp y dv.hasFDerivAt).fderiv];rfl
 have split(z:Y):z=p 0 z • e 0+p 1 z • e 1:=by ext <;>simp [p,e,trueChargedAngularBasis,nativeOriginalMaterialCoordinate]
 have row(i j:Fin 2):D (V y) (e i) (e j)+G y (J (e i)) (e j)+G y (e i) (J (e j))=0:=by
   conv_lhs =>
     lhs;lhs;rw [split (V y)]
   conv_lhs =>
     lhs;rhs;rw [split (J (e i))]
   conv_lhs =>
     rhs;rw [split (J (e j))]
   simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,dx,dw]
   have h:=rows i j
   simp only [Fin.sum_univ_two] at h
   linarith only [h]
 intro u w
 change D (V y) u w+G y (J u) w+G y u (J w)=0
 conv_lhs => rw [split u,split w]
 simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 linear_combination (p 0 u)*(p 0 w)*row 0 0 + (p 0 u)*(p 1 w)*row 0 1 + (p 1 u)*(p 0 w)*row 1 0 + (p 1 u)*(p 1 w)*row 1 1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_frechet_metric_transport_of_the_same_actual_material_field_is_zero_on_all_angular_columns_from_its_original_coordinate_Killing_rows
