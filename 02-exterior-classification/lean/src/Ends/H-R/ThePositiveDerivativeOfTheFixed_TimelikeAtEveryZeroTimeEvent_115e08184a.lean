import C30RSeatEndsOnAnyContinuousMeasuredAngularGaugeThePositiveSideAgreementAndStationaryLogIdentityPreserveTheActualTimelikeAndFutureColumnsOfTheSameMaterialCurve
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- At a fixed receiving angle the material log may depend nonlinearly on
the original time. Its actual positive derivative multiplies the same vector. -/
theorem the_genuine_increasing_stationary_time_of_a_wholly_attained_original_corner_body_preserves_the_true_future_normal_at_its_unchanged_zero_time_reference
 {C:Type*}(H:ClassificationInput (M:=M) (S:=S))(J:ℝ×ℝ×C→M)(curve:ℝ→C→ℝ→M)
 (ξ:ℝ→C→ℝ)(w:C→ℝ)(δ:ℝ)
 (hit:∀r∈Ioo (0:ℝ) δ,∀t y,J (r,t,y)=curve r y (ξ t y+w y))
 (zero:∀y,ξ 0 y=0)(advance:∀y,0<deriv (fun t=>ξ t y) 0)
 (future:∀r∈Ioo (0:ℝ) δ,∀y,MDifferentiableAt RModel STModel (curve r y) (w y) ∧ FutureTimelike H.g H.timeDirection (curve r y (w y)) (velocity (curve r y) (w y))):
 ∀r∈Ioo (0:ℝ) δ,∀y,let f:=fun t:ℝ=>J (r,t,y)
   FutureTimelike H.g H.timeDirection (f 0) (velocity f 0):=by
 intro r hr y f
 let c:=curve r y
 let ψ:=fun t:ℝ=>ξ t y+w y
 let a:=deriv (fun t=>ξ t y) 0
 have ap:0<a:=advance y
 have ds:DifferentiableAt ℝ (fun t=>ξ t y) 0:=differentiableAt_of_deriv_ne_zero ap.ne'
 have hs:HasDerivAt ψ a 0:=ds.hasDerivAt.add_const (w y)
 have val:ψ 0=w y:=by change ξ 0 y+w y=w y;rw [zero,zero_add]
 have regular:MDifferentiableAt RModel STModel c (ψ 0):=val ▸ (future r hr y).1
 have both:f=c∘ψ:=funext (fun t=>hit r hr t y)
 have mark:f 0=c (w y):=(congrFun both 0).trans (congrArg c val)
 have vel:velocity f 0=a • velocity c (w y):=by
   rw [both]
   exact (horizon_actual_velocity_reparametrization c ψ 0 a regular hs).trans (congrArg (fun s:ℝ=>a • velocity c s) val)
 have old:= (future r hr y).2
 constructor
 · rw [mark,vel]
   simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg ap (mul_neg_of_pos_of_neg ap old.1)
 · rw [mark,vel]
   simpa only [map_smul,smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg ap old.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_increasing_stationary_time_of_a_wholly_attained_original_corner_body_preserves_the_true_future_normal_at_its_unchanged_zero_time_reference
