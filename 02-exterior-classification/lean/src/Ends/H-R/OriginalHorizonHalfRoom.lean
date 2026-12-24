import C30RSeatEndsTrueOpenHalfRoom
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_DEFINING_HEIGHT_AND_ITS_TRUE_RADICAL_ON_AN_ORIGINAL_ORDINARY_SHEET_HAVE_THE_FULL_SMOOTH_GERM_OF_THE_ORIGINAL_INPUT
import TOD6_HORIZON_GENERATOR_ACTUAL_OUTSIDE_DEFINING_AFFINE_GERM_R6
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_VISIBLE_ORDINARY_HORIZON_POINT_CONSTRUCTS_ITS_OWN_GENUINE_NULL_GENERATOR_SCREEN_AND_TRANSVERSE_NORMALIZED_ON_THE_SAME_SMOOTH_PHYSICAL_HEIGHT_AND_STATIONARY_FIELD_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- The authentic original ordinary horizon itself, not an externally provided
signed defining function, selects the positive half of any of its genuine
four-dimensional full-rank material rooms. Once one transverse ray enters
the DOC, the sign holds also for all varying time and angular coordinates. -/
theorem the_original_visible_horizon_in_a_true_full_rank_material_chart_has_the_whole_positive_radius_half_germ_as_its_own_exterior
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(hp:p∈H.Hplus)
    (J:ℝ×E→M)(y:E)(J₀:J (0,y)=p)(onSheet:∀ᶠ x in 𝓝 y,J (0,x)∈H.HplusClosed)
    (enter:∀ᶠ r in 𝓝[>] (0:ℝ),J (r,y)∈H.outside):
    let e:=extChartAt STModel p;let F:=fun z:ℝ×E=>e (J z)
    (∀ᶠ z in 𝓝 ((0:ℝ),y),J z∈e.source)→ContDiffAt ℝ ∞ F (0,y)→
    Surjective (fderiv ℝ F (0,y))→
    ∀ᶠ z:ℝ×E in 𝓝 (0,y),J z∈H.outside ↔ 0<z.1:=by
  intro e F inside fs onto
  obtain ⟨V,_,_,D,rig,_,k,X,Y,N,_,_,_,pair,_,_,_,_,_,normal⟩:=
    H.every_true_visible_ordinary_future_event_owns_a_native_null_screen_frame_normalized_on_the_exact_original_defining_height_and_stationary_field p hp.1 hp.2
  let h:=horizonActualGraphDefining D.b
  obtain ⟨h0,hs,geom⟩:=D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ_at_full_original_smoothness rig
  let a:=fun z:ℝ×E=>D.L.symm (F z-e p)
  have f₀:F (0,y)=e p:=congrArg e J₀
  have a₀:a (0,y)=0:=by change D.L.symm (F (0,y)-e p)=0;rw [f₀,sub_self,map_zero]
  have as:ContDiffAt ℝ ∞ a (0,y):=D.L.symm.contDiff.contDiffAt.comp _ (fs.sub contDiffAt_const)
  have dh:ContDiffAt ℝ ∞ (h∘a) (0,y):=(show ContDiffAt ℝ ∞ h (a (0,y)) from a₀.symm ▸ hs).comp _ as
  have real:∀ᶠ z:ℝ×E in 𝓝 (0,y),e.symm (e p+D.L (a z))=J z:=by
    filter_upwards [inside] with z hz
    change e.symm (e p+D.L (D.L.symm (F z-e p)))=J z
    rw [D.L.apply_symm_apply,add_sub_cancel];exact e.left_inv hz
  have az:Tendsto a (𝓝 ((0:ℝ),y)) (𝓝 0):=a₀ ▸ as.continuousAt.tendsto
  have horizon:∀ᶠ z:ℝ×E in 𝓝 (0,y),J z∈H.HplusClosed ↔ (h∘a) z=0:=by
    filter_upwards [az.eventually geom,real] with z hz r
    exact r ▸ hz.1
  have out:∀ᶠ z:ℝ×E in 𝓝 (0,y),J z∈H.outside ↔ (h∘a) z<0:=by
    filter_upwards [az.eventually D.original_horizon_outside_defining_affine_germ,real] with z hz r
    exact r ▸ hz
  have t₀:Tendsto (fun u:E=>((0:ℝ),u)) (𝓝 y) (𝓝 (0,y)):=(continuous_const.prodMk continuous_id).continuousAt
  have zero:∀ᶠ u in 𝓝 y,(h∘a) (0,u)=0:=by
    filter_upwards [t₀.eventually horizon,onSheet] with u atU hu
    exact atU.mp hu
  have wrn:∀ᶠ r in 𝓝[>] (0:ℝ),(h∘a) (r,y)<0:=by
    have t:Tendsto (fun r:ℝ=>(r,y)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ),y)):=(continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    filter_upwards [t.eventually out,enter] with r atR er;exact atR.mp er
  have price:fderiv ℝ h 0 (D.L.symm (chartForward p p N))=1:=(normal N).symm.trans pair
  let L:=fderiv ℝ F (0,y)
  have da:HasFDerivAt a (D.L.symm.toContinuousLinearMap.comp L) (0,y):=by
    have j:=D.L.symm.hasFDerivAt.comp ((0:ℝ),y) ((fs.differentiableAt (by simp)).hasFDerivAt.sub_const (e p))
    exact j
  have act:HasFDerivAt (h∘a) ((fderiv ℝ h 0).comp (D.L.symm.toContinuousLinearMap.comp L)) (0,y):=by
    have hh:HasFDerivAt h (fderiv ℝ h 0) (a (0,y)):=a₀.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
    exact hh.comp _ da
  have non:fderiv ℝ (h∘a) (0,y)≠0:=by
    intro eq
    obtain ⟨v,hv⟩:=onto (chartForward p p N)
    have falsehood:=DFunLike.congr_fun (act.fderiv.symm.trans eq) v
    change fderiv ℝ h 0 (D.L.symm (L v))=0 at falsehood
    rw [show L v=chartForward p p N from hv,price] at falsehood
    exact one_ne_zero falsehood
  have localDiff:∀ᶠ z in 𝓝 ((0:ℝ),y),DifferentiableAt ℝ (h∘a) z:=((dh.of_le (by simp : (1:WithTop ENat)≤∞)).eventually (by simp)).mono (fun _ d=>d.differentiableAt (by simp))
  have sign:=(a_regular_native_horizon_containing_the_whole_true_zero_slice_has_one_uniformly_selected_positive_open_half_room_from_one_entering_true_radial_ray (h∘a) y dh localDiff zero non wrn).2
  filter_upwards [out,sign] with z traced signed;exact traced.trans signed
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_visible_horizon_in_a_true_full_rank_material_chart_has_the_whole_positive_radius_half_germ_as_its_own_exterior
