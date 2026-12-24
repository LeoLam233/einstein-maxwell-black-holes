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

def actualOriginalChargedElectricScalar
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (x:C):ℝ:=(A x).A.ψ (chargedGaussianAngleInjection (chartAt Y x x))

def actualOriginalChargedMagneticForm
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (x:C)(u v:TangentSpace PC x):ℝ:=
 let e:=chartAt Y x;let d:=mfderiv PC PC e x
 (A x).A.ζ (chargedGaussianAngleInjection (e x))*chargedTrueScreenArea (d u) (d v)

/-- The scalar electric coefficient and the oriented magnetic two-form come
from one genuine four-dimensional original Faraday field. -/
theorem each_genuine_original_charged_screen_chart_reads_one_global_electric_scalar_and_one_global_oriented_angular_faraday_form
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (i x:C)(sx:x∈(chartAt Y i).source)(bx:chartAt Y i x∈Metric.ball (chartAt Y i i) (A i).d)(u v:TangentSpace PC x):
 let f:=chartAt Y i;let d:=mfderiv PC PC f x
 actualOriginalChargedElectricScalar A x=(A i).A.ψ (chargedGaussianAngleInjection (f x)) ∧
 actualOriginalChargedMagneticForm A x u v=(A i).A.ζ (chargedGaussianAngleInjection (f x))*chargedTrueScreenArea (d u) (d v):=by
 intro f d
 let e:=chartAt Y x;let P:=chargedGaussianNativeAngularChange x i
 have es:x∈e.source:=mem_chart_source Y x
 have back:e.symm (e x)=x:=e.left_inv es
 have y0:P (e x)=f x:=congrArg (fun k:C=>f k) back
 have bs:e.symm (e x)∈f.source:=back.symm ▸ sx
 have byy:P (e x)∈Metric.ball (f i) (A i).d:=y0.symm ▸ bx
 have h₀:e x∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
 have data:=the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A x i (e x) h₀ bs byy
 have psi:(A x).A.ψ (chargedGaussianAngleInjection (e x))=(A i).A.ψ (chargedGaussianAngleInjection (P (e x))):=by
   simpa only [chargedTrueAngularAxisPoint,zero_smul,zero_add] using data.1.2
 have mag(a b:Y):(A x).A.ζ (chargedGaussianAngleInjection (e x))*chargedTrueScreenArea a b=
   (A i).A.ζ (chargedGaussianAngleInjection (P (e x)))*chargedTrueScreenArea (fderiv ℝ P (e x) a) (fderiv ℝ P (e x) b):=by
   simpa only [chargedTrueAngularAxisPoint,zero_smul,zero_add] using data.2.2.2 a b
 have pe:ContDiffAt ℝ ∞ P (e x):=(the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane x i (e x) (e.map_source es) bs).1
 have ec:ContMDiffAt PC PC ∞ e x:=(contMDiffOn_chart (I:=PC) (x:=x)).contMDiffAt (e.open_source.mem_nhds es)
 have same:P ∘ e=ᶠ[𝓝 x](f:C→Y):=by
   filter_upwards [e.open_source.mem_nhds es] with y hy
   exact congrArg (fun z:C=>f z) (e.left_inv hy)
 have coord(w:TangentSpace PC x):fderiv ℝ P (e x) (mfderiv PC PC e x w)=d w:=by
   have h:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=P) (f:=(e:C→Y)) x ((contMDiffAt_iff_contDiffAt.mpr pe).mdifferentiableAt (by simp)) (ec.mdifferentiableAt (by simp)) w
   rw [same.mfderiv_eq,mfderiv_eq_fderiv] at h
   exact h.symm
 constructor
 · exact psi.trans (congrArg (fun z=>(A i).A.ψ (chargedGaussianAngleInjection z)) y0)
 · change (A x).A.ζ (chargedGaussianAngleInjection (e x))*chargedTrueScreenArea _ _=_
   rw [mag,coord u,coord v,y0]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_genuine_original_charged_screen_chart_reads_one_global_electric_scalar_and_one_global_oriented_angular_faraday_form
