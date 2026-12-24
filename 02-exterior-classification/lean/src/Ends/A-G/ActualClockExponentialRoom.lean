import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_UNIT_OUTWARD_NULL_OF_THE_SMOOTH_AFFINE_CLOCK_CUT_IS_JOINTLY_SMOOTH_IN_EVERY_ACTUAL_CHART_EVEN_WHEN_THE_ORIGINAL_TIME_ORIENTATION_FIELD_IS_ONLY_CONTINUOUS_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_OUTWARD_NULL_EXPONENTIAL_FROM_THE_ACTUAL_ONE_SHEET_CLOCK_LEVEL_HAS_A_GENUINE_FOUR_DIMENSIONAL_SMOOTH_INVERSE_AT_EACH_ATTAINED_ZERO_RADIUS_EVENT_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_TRANSVERSE_EXPONENTIAL_OF_THE_ACTUAL_SINGLE_NULL_SHEET_HAS_THE_ORIGINAL_GAUSSIAN_NULL_RADIAL_ROW_ON_A_UNIFORM_SIGNED_NEIGHBORHOOD_WITHOUT_SUPPLYING_ANY_RADIAL_GEODESIC_OR_CHART_IVP_R4
import C30RSeatEndsTrueTransverseTimeNormal
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- Take the true four-dimensional transverse exponential from the
three-dimensional spacetime material chart itself. All three physical
launch velocities are its actual derivatives. Thus neither separate
smooth coordinate components of the transverse field nor an auxiliary
radial ODE, inverse chart, or base-coordinate Gaussian row is an input. -/
theorem the_true_material_clock_sheet_in_one_genuine_angle_chart_constructs_its_own_smooth_normal_actual_radial_exponential_and_open_four_dimensional_inverse_at_the_written_origin
    (H:ClassificationInput (M:=M) (S:=S))(b:(ℝ×(ℝ×ℝ))→M)(x:ℝ×(ℝ×ℝ))(c:M)
    (hc:b x∈(extChartAt STModel c).source):
    let E:=ℝ×(ℝ×ℝ);let I:=𝓘(ℝ,E);let D:=fun z=>mfderiv I STModel b z
    let i:E:=(1,0);let j:E:=(0,(1,0));let m:E:=(0,(0,1))
    let k:=fun z=>D z i;let X:=fun z=>D z j;let Y:=fun z=>D z m
    let N:=fun z=>H.originalHorizonPhysicalTransverse (b z) (k z) (X z) (Y z) (H.timeDirection (b z))
    let e:=extChartAt STModel c;let F:=fun z:ℝ×E=>e (H.actualExpBase (b z.2,z.1 • N z.2))
    (∀ᶠ z in 𝓝 x,ContMDiffAt I STModel ∞ b z ∧ (∀v:E,H.g (b z) (k z) (D z v)=0) ∧
      H.g (b z) (k z) (H.timeDirection (b z))<0 ∧ 0<horizonScreenGramDet (H.g (b z)) (X z) (Y z))→
    Injective (D x)→
    (∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ (fun t=>chartForward c (b t) (N t)) z) ∧
    (∃J:OpenPartialHomeomorph (ℝ×E) SpaceTimeModel,(0,x)∈J.source ∧ e (b x)∈J.target ∧
      (∀z,J z=F z) ∧ J.symm (e (b x))=(0,x) ∧ ContDiffAt ℝ ∞ J.symm (e (b x)) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),x),J.symm (F z)=z) ∧ ∀ᶠ w in 𝓝 (e (b x)),F (J.symm w)=w) ∧
    ∃ε>0,∃O:Set E,IsOpen O ∧ x∈O ∧ ∀z∈Ioo (-ε) ε ×ˢ O,
      H.actualExpBase (b z.2,z.1 • N z.2)∈e.source ∧
      immersionMetric (coordTensor H.g c) F z (1,0) (1,0)=0 ∧
      ∀w:ℝ×E,immersionMetric (coordTensor H.g c) F z w (1,0)=H.g (b z.2) (D z.2 w.2) (N z.2):=by
  intro E I D i j m k X Y N e F data inj
  have near:∀ᶠ z in 𝓝 x,b z∈e.source:=(data.self_of_nhds).1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source c).mem_nhds hc)
  obtain ⟨O,subset,oo,ox⟩:=mem_nhds_iff.mp (data.and near)
  have sm(z:E)(hz:z∈O):ContMDiffAt I STModel ∞ b z:=(subset hz).1.1
  have src(z:E)(hz:z∈O):b z∈e.source:=(subset hz).2
  have bs(z:E)(hz:z∈O):ContDiffAt ℝ ∞ (fun a:E=>e (b a)) z:=by
    have cs:ContMDiffAt STModel STModel ∞ e (b z):=contMDiffAt_extChartAt' (by simpa only [e, extChartAt_source] using src z hz)
    exact contMDiffAt_iff_contDiffAt.mp (cs.comp z (sm z hz))
  have df(z:E)(hz:z∈O)(a:E):fderiv ℝ (fun a:E=>e (b a)) z a=chartForward c (b z) (D z a):=by
    have es:ContMDiffAt STModel STModel ∞ e (b z):=contMDiffAt_extChartAt' (by simpa only [e, extChartAt_source] using src z hz)
    have r:=mfderiv_comp_apply z (es.mdifferentiableAt (by decide)) ((sm z hz).mdifferentiableAt (by decide)) a
    rw [mfderiv_eq_fderiv] at r;exact r
  have col(z:E)(hz:z∈O)(v:E):ContDiffAt ℝ ∞ (fun h:E=>chartForward c (b h) (D h v)) z:=by
    have reg:ContDiffAt ℝ ∞ (fun h:E=>fderiv ℝ (fun a:E=>e (b a)) h v) z:=((bs z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    apply reg.congr_of_eventuallyEq
    filter_upwards [oo.mem_nhds hz] with t ht;exact (df t ht v).symm
  have terms(z:E)(hz:z∈O):H.g (b z) (k z) (k z)=0 ∧ H.g (b z) (k z) (X z)=0 ∧ H.g (b z) (k z) (Y z)=0 ∧
      H.g (b z) (k z) (H.timeDirection (b z))<0 ∧ 0<horizonScreenGramDet (H.g (b z)) (X z) (Y z):=by
    obtain ⟨_,g,f,d⟩:=(subset hz).1
    exact ⟨g i,g j,g m,f,d⟩
  have ns(z:E)(hz:z∈O):ContDiffAt ℝ ∞ (fun h:E=>chartForward c (b h) (N h)) z:=
    H.the_true_unit_outward_null_normal_of_the_clock_cut_is_jointly_smooth_in_its_actual_spacetime_chart_from_the_three_smooth_generator_and_screen_slots_without_assuming_a_smooth_time_orientation_field b k X Y z c (sm z hz).continuousAt (src z hz) (bs z hz) (col z hz i) (col z hz j) (col z hz m) (by filter_upwards [oo.mem_nhds hz] with t ht; exact terms t ht)
  have slots(z:E)(hz:z∈O):H.g (b z) (k z) (N z)=1 ∧ H.g (b z) (N z) (N z)=0:=by
    obtain ⟨n,xx,yy,f,d⟩:=terms z hz
    have a:=H.original_horizon_physical_transverse_slots (b z) (k z) (X z) (Y z) (H.timeDirection (b z)) n xx yy f.ne d.ne' f
    exact ⟨a.1,a.2.2.2.1⟩
  let D₀:=fderiv ℝ (fun a:E=>e (b a)) x
  let K:=chartForward c (b x) (k x)
  let g:=chartB (coordTensor H.g c) (e (b x))
  have read(v w:TVec (b x)):g (chartForward c (b x) v) (chartForward c (b x) w)=H.g (b x) v w:=by
    change chartB (coordTensor H.g c) (e (b x)) _ _=_
    rw [chartB_read_at_source H.g c (b x) hc,chartBackward_forward c (b x) hc,chartBackward_forward c (b x) hc]
  have inv:Injective D₀:=by
    intro v w eq
    apply inj
    have e':chartForward c (b x) (D x v)=chartForward c (b x) (D x w):=(df x ox v).symm.trans (eq.trans (df x ox w))
    exact (chartBackward_forward c (b x) hc _).symm.trans ((congrArg (chartBackward c (b x)) e').trans (chartBackward_forward c (b x) hc _))
  have zero(v:E):g K (D₀ v)=0:=(congrArg (g K) (df x ox v)).trans ((read _ _).trans ((subset ox).1.2.1 v))
  have one:g K (chartForward c (b x) (N x))=1:=(read _ _).trans (slots x ox).1
  have dim:Module.finrank ℝ (ℝ×E)=Module.finrank ℝ SpaceTimeModel:=by simp [E,SpaceTimeModel,Module.finrank_prod]
  have inverse:=H.the_true_exponential_of_the_normalized_outward_null_on_a_regular_original_clock_sheet_has_an_actual_four_dimensional_local_inverse_at_its_genuine_zero_radius_points b N x c hc (sm x ox).continuousAt (bs x ox) (ns x ox) dim K inv zero one
  obtain ⟨eps,ep,V,vo,xv,sub,rows⟩:=H.the_transverse_exponential_of_the_original_single_sheet_pays_the_same_physical_Gaussian_null_radial_row_on_one_uniform_strictly_positive_gauge_radius_directly_from_its_zero_section b N O oo x ox c src (fun z hz=>(sm z hz).continuousAt.continuousWithinAt) bs ns (fun z hz=>(slots z hz).2)
  refine ⟨(by filter_upwards [oo.mem_nhds ox] with t ht; exact ns t ht),inverse,eps,ep,V,vo,xv,?_⟩
  intro z hz
  obtain ⟨source,null,all⟩:=rows z hz
  refine ⟨source,null,?_⟩
  intro w
  have zz:=sub hz.2
  have back:chartBackward c (b z.2) (fderiv ℝ (fun a:E=>e (b a)) z.2 w.2)=D z.2 w.2:=
    (congrArg (chartBackward c (b z.2)) (df z.2 zz w.2)).trans (chartBackward_forward c (b z.2) (src z.2 zz) _)
  exact (all w).trans (congrArg (fun v:SpaceTimeModel=>H.g (b z.2) v (N z.2)) back)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_material_clock_sheet_in_one_genuine_angle_chart_constructs_its_own_smooth_normal_actual_radial_exponential_and_open_four_dimensional_inverse_at_the_written_origin