import TOD2_CORNER_ACTUAL_NORMAL_AFFINE_MULTIPLIER_DERIVATIVE
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem a_return_isometry_on_an_actual_fixed_surface_kills_the_normal_multiplier_derivative_by_the_opposite_null_slot_without_requiring_a_parallel_normal
    {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X](g:Cov2)(q L:X→SpaceTimeModel)(a:X→ℝ)(y u:X)
    (B:ChartBilinear)(J:SpaceTimeModel→L[ℝ]SpaceTimeModel)(l:SpaceTimeModel)
    (sm:DifferentiableAt ℝ L y)(sa:DifferentiableAt ℝ a y)(pos:0<a y)(pair:B l (L y)≠0)
    (iso:∀v w,B (J v) (J w)=B v w)(opp:J l=(a y)⁻¹ • l)
    (native:normCutPullNabla g q (fun z=>a z • L z) y u=J (normCutPullNabla g q L y u)):
    fderiv ℝ a y u=0:=by
  let C:=normCutPullNabla g q L y u;let d:=fderiv ℝ a y u
  have cov:d • L y+a y • C=J C:=by
    rw [EMClassification.WedgeEdge.original_normal_pull_covariant_smul g q L a y u sa sm] at native
    exact native
  have iv:=iso l C
  rw [opp] at iv
  have scaled:B ((a y)⁻¹ • l) (J C)=(a y)⁻¹*(B l (J C)):=congrArg (fun f:SpaceTimeModel→L[ℝ]ℝ=>f (J C)) (B.map_smul (a y)⁻¹ l)
  have iv':(a y)⁻¹*(B l (J C))=B l C:=scaled.symm.trans iv
  have iz:B l (J C)=a y*(B l C):=by calc
    B l (J C)=a y*((a y)⁻¹*(B l (J C))):=by rw [←mul_assoc,mul_inv_cancel₀ (ne_of_gt pos),one_mul]
    _=a y*(B l C):=congrArg (a y*·) iv'
  have e:=congrArg (fun v:SpaceTimeModel=>B l v) cov
  change B l (d • L y+a y • C)=B l (J C) at e
  simp only [map_add,map_smul,smul_eq_mul,iz] at e
  have xp:d*(B l (L y))=0:=by linarith only [e]
  exact (mul_eq_zero.mp xp).resolve_right pair
end
end EMClassification
#print axioms EMClassification.a_return_isometry_on_an_actual_fixed_surface_kills_the_normal_multiplier_derivative_by_the_opposite_null_slot_without_requiring_a_parallel_normal
