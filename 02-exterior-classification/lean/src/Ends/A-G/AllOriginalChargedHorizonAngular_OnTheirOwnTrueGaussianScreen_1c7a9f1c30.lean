import C30RSeatEndsTheNormalizedDensityOfTheActualChargedHorizonGivesTheGenuineRadialChangeAndItsOriginalMetricOnAllPhysicalSpacetimeTangentColumnsR4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

def actualOriginalChargedTangentGram
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (x:C)(u v:TangentSpace PC x):ℝ:=
 let e:=chartAt Y x;let d:=mfderiv PC PC e x
 originalChargedAngularGram (A x).A (chargedGaussianAngleInjection (e x)) (d u) (d v)

/-- Each local Gram and each pair of true tangent columns read that same
intrinsic bilinear form, with transitions from the actual charged metric. -/
theorem every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (i x:C)(sx:x∈(chartAt Y i).source)(bx:chartAt Y i x∈Metric.ball (chartAt Y i i) (A i).d)(u v:TangentSpace PC x):
 let f:=chartAt Y i;let d:=mfderiv PC PC f x
 actualOriginalChargedTangentGram A x u v=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (f x)) (d u) (d v):=by
 intro f d
 let e:=chartAt Y x;let P:=chargedGaussianNativeAngularChange x i
 have es:x∈e.source:=mem_chart_source Y x
 have back:e.symm (e x)=x:=e.left_inv es
 have y0:P (e x)=f x:=congrArg (fun k:C=>f k) back
 have bs:e.symm (e x)∈f.source:=back.symm ▸ sx
 have byy:P (e x)∈Metric.ball (f i) (A i).d:=y0.symm ▸ bx
 have h₀:e x∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
 have written:∀a b:Y,chargedTrueScreenG (A x).A (chargedGaussianAngleInjection (e x)) a b=
   chargedTrueScreenG (A i).A (chargedGaussianAngleInjection (P (e x))) (fderiv ℝ P (e x) a) (fderiv ℝ P (e x) b):=by
   have h:=(the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A x i (e x) h₀ bs byy).2.2.1
   simpa only [chargedTrueAngularAxisPoint,zero_smul,zero_add] using h
 have pe:ContDiffAt ℝ ∞ P (e x):=(the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane x i (e x) (e.map_source es) bs).1
 have ec:ContMDiffAt PC PC ∞ e x:=(contMDiffOn_chart (I:=PC) (x:=x)).contMDiffAt (e.open_source.mem_nhds es)
 have same:P ∘ e=ᶠ[𝓝 x](f:C→Y):=by
   filter_upwards [e.open_source.mem_nhds es] with y hy
   exact congrArg (fun z:C=>f z) (e.left_inv hy)
 have coord(w:TangentSpace PC x):fderiv ℝ P (e x) (mfderiv PC PC e x w)=d w:=by
   have h:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=P) (f:=(e:C→Y)) x ((contMDiffAt_iff_contDiffAt.mpr pe).mdifferentiableAt (by simp)) (ec.mdifferentiableAt (by simp)) w
   rw [same.mfderiv_eq,mfderiv_eq_fderiv] at h
   exact h.symm
 change originalChargedAngularGram (A x).A (chargedGaussianAngleInjection (e x)) _ _=_
 rw [originalChargedAngularGram_apply,originalChargedAngularGram_apply,written,coord u,coord v,y0]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_genuine_Gaussian_horizon_angle_chart_reads_the_same_physical_tangent_Gram_with_its_own_actual_manifold_derivative
