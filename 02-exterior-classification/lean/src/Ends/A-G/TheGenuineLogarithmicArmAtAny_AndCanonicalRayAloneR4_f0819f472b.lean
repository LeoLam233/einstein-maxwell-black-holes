import C30RSeatEndsARealAttainedOriginExtendsTheWholeSmoothPositiveGaussianAxisByOneShortPhysicalFlightFromAnInteriorSampleWithNoAssumptionOnMissingOriginsR5
import C30RSeatEndsTheOriginalMixedComponentWithARealReturnOwnsOnEachLogarithmicHalfOneOpenPeriodicElectrovacuumGaussianSourceWithItsActualNonaffinityAndMaterialZeroTimeReferenceR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- The affine velocity which must be flown backward is not a separate
smooth choice. Take the genuine phase law, differentiate its actual
position in one ambient chart, and use that derivative along the
positive sample. Only this one label is assumed to attain its origin. -/
theorem the_actual_geodesic_phase_of_any_positive_arm_with_a_smooth_open_event_map_is_physically_smooth_across_an_attained_zero_of_that_single_label
    [T2Space M](H:ClassificationInput (M:=M) (S:=S))(c:ℝ→E→M×SpaceTimeModel)(x:E)
    (ge:∀y t,0<t→H.GeoAt (fun s=>c s y) t)(atZero:H.GeoAt (fun s=>c s x) 0)
    (onSheet:∀a:ℝ,0<a→∀ᶠ z:ℝ×E in 𝓝 (a,x),ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (fun b:ℝ×E=>(c b.1 b.2).1) z):
    ∃a:ℝ,0<a ∧ let F:=fun z:ℝ×E=>H.actualExpBase ((c a z.2).1,(z.1-a) • (c a z.2).2)
      ∃U:Set (ℝ×E),IsOpen U ∧ ((0:ℝ),x)∈U ∧
        (∀z∈U,F z∈(extChartAt STModel (c 0 x).1).source ∧ ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ F z) ∧
        (∀z∈U,0<z.1→F z=(c z.1 z.2).1) ∧ F (0,x)=(c 0 x).1 ∧
        ∀y:E,((0:ℝ),y)∈U→Tendsto (fun t:ℝ=>(c t y).1) (𝓝[>] 0) (𝓝 (F (0,y))):=by
  classical
  let p:=(c 0 x).1;let e:=extChartAt STModel p
  let base:=fun z:ℝ×E=>(c z.1 z.2).1
  let sheet:=e∘base
  have sv:p∈e.source:=mem_extChartAt_source p
  apply one_attained_finite_affine_origin_and_the_smooth_positive_samples_of_its_very_own_ordinary_arm_construct_a_smooth_physical_signed_axis_room_across_that_origin H c x p ge (atZero.cont.tendsto.mono_left nhdsWithin_le_nhds)
  · exact ⟨_,(atZero.read p sv).continuousAt.snd.tendsto.mono_left nhdsWithin_le_nhds⟩
  intro a ap asrc
  have whole:∀ᶠ z:ℝ×E in 𝓝 (a,x),ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ base z ∧ base z∈e.source ∧ 0<z.1:=by
    filter_upwards [onSheet a ap,(onSheet a ap).self_of_nhds.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds asrc),
      (isOpen_lt continuous_const (continuous_fst:Continuous (@Prod.fst ℝ E))).mem_nhds ap] with z h h' h''
    exact ⟨h,h',h''⟩
  have bw(z:ℝ×E)(dz:ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ base z)(src:base z∈e.source):ContDiffAt ℝ ∞ sheet z:=by
    have er:ContMDiffAt STModel STModel ∞ e (base z):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
    exact contMDiffAt_iff_contDiffAt.mp (er.comp z dz)
  have side:Tendsto (fun y:E=>(a,y)) (𝓝 x) (𝓝 (a,x)):=tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨O,hold,oo,ox⟩:=mem_nhds_iff.mp (side.eventually whole)
  have derivative(y:E)(hy:y∈O):
      fderiv ℝ sheet (a,y) (1,0)=chartForward p (c a y).1 (c a y).2:=by
    obtain ⟨os,ss,_⟩:=hold hy
    have hat:HasDerivAt (fun t:ℝ=>(t,y)) ((1:ℝ),(0:E)) a:=(hasDerivAt_id' a).prodMk (hasDerivAt_const a y)
    have outerD:HasFDerivAt sheet (fderiv ℝ sheet (a,y)) (a,y):=((bw (a,y) os ss).differentiableAt (by simp)).hasFDerivAt
    have d:HasDerivAt (fun t:ℝ=>e (c t y).1) (fderiv ℝ sheet (a,y) (1,0)) a:=by
      change HasDerivAt (sheet ∘ (fun t:ℝ=>(t,y))) _ a
      exact HasFDerivAt.comp_hasDerivAt (l:=sheet) (l':=fderiv ℝ sheet (a,y)) (f:=fun t:ℝ=>(t,y)) (f':=((1:ℝ),(0:E))) a outerD hat
    have g:HasDerivAt (fun t:ℝ=>e (c t y).1) (chartForward p (c a y).1 (c a y).2) a:=((ge y a ap).read p ss).fst
    exact d.unique g
  filter_upwards [oo.mem_nhds ox] with y hy
  obtain ⟨os,ss,_⟩:=hold hy
  have rs:ContDiffAt ℝ ∞ (fun z:ℝ×E=>fderiv ℝ sheet z (1,0)) (a,y):=((bw _ os ss).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have incl:ContDiffAt ℝ ∞ (fun u:E=>(a,u)) y:=contDiffAt_const.prodMk contDiffAt_id
  exact ⟨os.comp y (contMDiffAt_iff_contDiffAt.mpr incl),(rs.comp y incl).congr_of_eventuallyEq ((oo.eventually_mem hy).mono (fun u h=>(derivative u h).symm))⟩

/-- Direct input of the original R20 mixed arm: its single physical
maximal affine phase, its positive scale, its actually reached positive
half, and its open smooth logarithmic horizon V. All smooth source
data are on the old positive arm. At one material label the existing
signed ray reaches its true affine fixed point. Its open smooth
physical axis really extends through that point. The theorem does not
try to create an old spacetime point at any truly missing origin. -/
theorem a_genuine_logarithmic_horizon_arm_of_the_same_old_spacetime_has_a_smooth_signed_physical_axis_at_every_actual_material_overlap_without_an_assumed_axis_gluing_map
    [T2Space M](H:ClassificationInput (M:=M) (S:=S))
    (L:E→M×SpaceTimeModel)(w A:E→ℝ)(κ:ℝ)(kp:0<κ)(x:E)
    (positive:∀y t,0<t→Real.exp (-w y)*t-A y∈H.originalCenteredAffineDomain (L y))
    (actual:-A x∈H.originalCenteredAffineDomain (L x))
    (logSheet:∀v:ℝ,∀ᶠ z:ℝ×E in 𝓝 (v,x),ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞
      (fun b:ℝ×E=>(H.originalCenteredAffinePhase (L b.2) (Real.exp (κ*b.1-w b.2)-A b.2)).1) z):
    let c:=fun (t:ℝ)(y:E)=>phaseScale (Real.exp (-w y))
       (H.originalCenteredAffinePhase (L y) (Real.exp (-w y)*t-A y))
    ∃a:ℝ,0<a ∧ let F:=fun z:ℝ×E=>H.actualExpBase ((c a z.2).1,(z.1-a) • (c a z.2).2)
      ∃U:Set (ℝ×E),IsOpen U ∧ ((0:ℝ),x)∈U ∧
        (∀z∈U,F z∈(extChartAt STModel (c 0 x).1).source ∧ ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ F z) ∧
        (∀z∈U,0<z.1→F z=(c z.1 z.2).1) ∧ F (0,x)=(H.originalCenteredAffinePhase (L x) (-A x)).1 ∧
        ∀y:E,((0:ℝ),y)∈U→Tendsto (fun t:ℝ=>(c t y).1) (𝓝[>] 0) (𝓝 (F (0,y))):=by
  intro c
  let K:=fun (u:ℝ)(y:E)=>Real.exp (-w y)*u-A y
  have curve(y:E)(t:ℝ)(inR:K t y∈H.originalCenteredAffineDomain (L y)):H.GeoAt (fun u=>c u y) t:=by
    let f:=H.originalCenteredAffinePhase (L y)
    let b:=Real.exp (-w y)
    have geo:H.GeoAt f (b*t+(-A y)):=(H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L y)).2.2.2.2 _ (by simpa only [←sub_eq_add_neg] using inR)
    have gs:H.GeoAt (fun u=>f (u+ -A y)) (b*t):=geo.shift
    simpa only [←sub_eq_add_neg] using (gs.affine_scale:H.GeoAt (fun u=>phaseScale b (f (b*u+ -A y))) t)
  have zero:K 0 x∈H.originalCenteredAffineDomain (L x):=by simpa [K] using actual
  have changeChart(z:ℝ×E)(hp:0<z.1):
      Real.exp (κ*(Real.log z.1/κ)-w z.2)-A z.2=K z.1 z.2:=by
    rw [show κ*(Real.log z.1/κ)=Real.log z.1 by field_simp [kp.ne']]
    have he : Real.exp (Real.log z.1-w z.2)=z.1*Real.exp (-w z.2):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hp]
    rw [he]; dsimp [K];ring
  have positiveSmooth(a:ℝ)(ap:0<a):∀ᶠ z:ℝ×E in 𝓝 (a,x),ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (fun b:ℝ×E=>(c b.1 b.2).1) z:=by
    let q:=fun z:ℝ×E=>(Real.log z.1/κ,z.2)
    have qreg(z:ℝ×E)(hp:0<z.1):ContDiffAt ℝ ∞ q z:=
      (((Real.contDiffAt_log.mpr hp.ne').comp z contDiffAt_fst).div_const κ).prodMk contDiffAt_snd
    have eq:∀ᶠ z:ℝ×E in 𝓝 (a,x),0<z.1:=(isOpen_lt continuous_const (continuous_fst:Continuous (@Prod.fst ℝ E))).mem_nhds ap
    filter_upwards [eq,(qreg (a,x) ap).continuousAt.tendsto.eventually (logSheet (Real.log a/κ))] with z hp s
    have rev:=s.comp z (contMDiffAt_iff_contDiffAt.mpr (qreg z hp))
    apply rev.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const (continuous_fst:Continuous (@Prod.fst ℝ E))).mem_nhds hp] with u h
    change (H.originalCenteredAffinePhase _ (K u.1 u.2)).1=_
    rw [←changeChart u h];rfl
  obtain ⟨a,ap,U,ou,ux,s,h,p,l⟩:=the_actual_geodesic_phase_of_any_positive_arm_with_a_smooth_open_event_map_is_physically_smooth_across_an_attained_zero_of_that_single_label H c x (fun y t hp=>curve y t (positive y t hp)) (curve x 0 zero) positiveSmooth
  exact ⟨a,ap,U,ou,ux,s,h,by simpa [c,phaseScale] using p,l⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_logarithmic_horizon_arm_of_the_same_old_spacetime_has_a_smooth_signed_physical_axis_at_every_actual_material_overlap_without_an_assumed_axis_gluing_map
