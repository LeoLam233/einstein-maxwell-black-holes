import TOD2_C30R_ACTUAL_THE_ENTIRE_REAL_STATIONARY_ACTION_ON_THE_GENUINE_POLAR_SECTION_DIFFERENTIATES_INTO_ITS_ONE_ORIGINAL_KILLING_COLUMN_AND_ALL_THREE_TRUE_SECTION_COLUMNS_AND_PRESERVES_THE_FULL_TRANSFORMED_METRIC_M366_R2
import TOD2_C30R_ACTUAL_THE_ORIGINAL_RAW_INVERSE_KERR_POLAR_CHART_IS_THE_TRUE_STATIONARY_FLOW_OF_THE_SAME_DIMENSIONFUL_DEVELOPED_SECTION_AS_AN_OPEN_GERM_AT_EVERY_NONPOLAR_POINT_M367
import TOD2_C30R_ACTUAL_THE_GENUINE_MASS_SCALED_POLAR_BACK_MAP_HAS_ITS_FULL_SIGNED_SPATIAL_JACOBIAN_AND_THE_ACTUAL_PHYSICAL_HODGE_ORIENTATION_IS_POSITIVE_ON_THE_WHOLE_NONPOLAR_ROOM_WITHOUT_NONZERO_FIELDS_M364

/-! The actual generated time column and its section clock in unit ADM coordinates, without spatial-time orthogonality or an assumed Jacobian identification. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric StationaryTransform StationaryRotation Tod4 ChartCovariance SpatialChartCovariance SpinEnd SpinClifford RestHarmonic PairedGeometry KNConverse Inverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualUnitDevelopedPhysicalPolarDifferential (m:ℝ) (J:E→L[ℝ]E):Inverse.V4→ₗ[ℝ]E:=
  m⁻¹ • (J.toLinearMap.comp (WithLp.linearEquiv 2 ℝ Inverse.V4).symm.toLinearMap)

theorem kn_actual_the_raw_inverse_polar_differential_of_the_ADM_development_itself_carries_the_normalized_original_Killing_generator_and_the_same_section_time_covector_without_any_frame_or_gauge_choice
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d:ℝ) (mp:0<D.sameADMMass) (dn:0≤d) (pm:P.M=D.sameADMMass)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (p N:OrbitSpace H.flow H.outside→ℝ) (source:∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧
      dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q))
    (y:E) (rd:d<axisRead 1 y-1) (angle:axisRead 2 y∈Ioo 0 Real.pi):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let m:=D.sameADMMass
    let l:=m*actualRoundLapseScale d
    let f:=fun z:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d z)
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d 0 R.symm o Q σ
    let back:=raw∘knActualQToShiftedCartesian P∘knActualUnitPolarToNativeQ m
    let s:=fun z:SpaceModel=>(σ (e.symm (f z))).val
    let J:=mfderiv NativeSpaceTimeModel STModel back y
    let j:=knActualUnitDevelopedPhysicalPolarDifferential m J
    let t:=actualRecoveryOriginalSectionClock H D σ
    let dt:=mfderiv STModel RModel t (back y)
    (∀q,e q=c+l • (Q q).val) → ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
      MDifferentiableAt NativeSpaceTimeModel STModel back y ∧
      j Inverse.station=D.a⁻¹ • H.T (back y) ∧ ∀v:Inverse.V4,dt (j v)=v 0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro m l f raw back s J j t dt marked smooth inverse
  let z:=restActualGraphProjection y
  let w:=s z
  let k:=m/D.a
  let B:=fun h:E=>H.flow.eval (k*h 0) (s (restActualGraphProjection h))
  obtain ⟨near,tail⟩:=kn_actual_the_true_inverse_Kerr_polar_chart_is_exactly_the_genuine_Killing_action_on_the_same_ADM_scaled_spatial_development_and_the_chosen_original_section_on_a_full_germ_of_each_interior_polar_event H D P d mp dn pm c R o Q e full σ sec p N source y rd angle marked
  have loc:f z∈e.target:=tail.self_of_nhds.1
  have fd:= (kn_actual_explicit_mass_scaled_nonpolar_development_has_its_true_signed_spatial_determinant_from_the_one_physical_rotation_three_angular_columns_and_radial_lapse c z R l d dn rd).1
  let κ:=fun q=>(σ q).val
  have ks:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp smooth
  have sd:MDifferentiableAt NativeSpaceModel STModel s z:=
    ((ks.contMDiffAt.comp (f z) (inverse.contMDiffAt (e.open_target.mem_nhds loc))).mdifferentiableAt (by simp)).comp z fd.mdifferentiableAt
  obtain ⟨bd,dj⟩:=kn_actual_the_full_time_and_spatial_differential_of_the_original_Killing_action_on_one_section_is_the_pushforward_of_its_genuine_generator_and_its_true_three_section_columns_at_every_time H s k y sd
  have bj:MDifferentiableAt NativeSpaceTimeModel STModel back y:=bd.congr_of_eventuallyEq near
  have raw_time:J (eAxis 0)=k • H.T (back y):=by
    let F:=H.flow.eval (k*y 0)
    let Df : E →L[ℝ] E := mfderiv STModel STModel F w
    let Ds : SpaceModel →L[ℝ] E := mfderiv NativeSpaceModel STModel s z
    let Bjet : E →L[ℝ] E := mfderiv NativeSpaceTimeModel STModel B y
    let T₀ : E := H.T w
    have tr : Df T₀ = H.T (F w) :=
      stationaryGenerator_pushforward H.flow H.T H.complete_generator (k*y 0) w ((H.metric_stationary _).1.contMDiffAt.mdifferentiableAt (by simp))
    have h : Bjet (eAxis 0)=Df ((k*(eAxis 0 0)) • T₀+Ds (restActualGraphProjection (eAxis 0))) :=
      dj (eAxis 0)
    rw [rest_actual_graph_projection_axis0,Ds.map_zero,add_zero,show eAxis 0 0=(1:ℝ) by simp [eAxis],
      mul_one,Df.map_smul,tr] at h
    let Ajet : E →L[ℝ] E := J
    have eqJ : Ajet = Bjet := by
      have e := Filter.EventuallyEq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel) near
      have cv : ((tangentSpaceCast STModel (B y) (back y)).toContinuousLinearMap : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E := rfl
      change Ajet = (tangentSpaceCast STModel (B y) (back y)).toContinuousLinearMap.comp Bjet at e
      rw [cv] at e
      have hid : (ContinuousLinearMap.id ℝ E).comp Bjet = Bjet := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      exact e.trans hid
    let T₁ : E := H.T (F w)
    let T₂ : E := H.T (back y)
    have eqT : T₁ = T₂ := congrArg (fun z : M => (H.T z : E)) near.self_of_nhds.symm
    change Ajet (eAxis 0)=k • T₂
    exact (congrArg (fun L : E →L[ℝ] E => L (eAxis 0)) eqJ).trans
      (h.trans (congrArg (fun v : E => k • v) eqT))
  have jT:j Inverse.station=D.a⁻¹ • H.T (back y):=by
    have base:(WithLp.toLp 2 Inverse.station:E)=eAxis 0:=by apply PiLp.ext; intro i; fin_cases i <;> rfl
    change m⁻¹ • J (WithLp.toLp 2 Inverse.station)=_
    rw [base,raw_time,smul_smul]
    exact congrArg (fun v:ℝ=>v • H.T (back y)) (show m⁻¹*k=D.a⁻¹ by change m⁻¹*(m*D.a⁻¹)=D.a⁻¹;rw [←mul_assoc,inv_mul_cancel₀ (show m≠0 from mp.ne'),one_mul])
  have timeEq: t∘back=(fun h:E=>m*axisRead 0 h):=by
    have h:=(kn_actual_the_true_section_clock_on_the_unit_polar_chart_is_adapted_on_all_points_and_its_genuine_differential_is_dt H D P d mp 0 R.symm o Q σ sec).1
    funext v
    have h':=congrFun h v
    change t (back v)/m=axisRead 0 v at h'
    exact ((div_eq_iff mp.ne').mp h').trans (mul_comm _ _)
  let x:=knActualRawPolarSectionPointInDOC H D P d 0 R.symm o Q σ y
  have td:MDifferentiableAt STModel RModel t (back y):=
    (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ smooth x).mdifferentiableAt (by simp)
  refine ⟨bj,jT,?_⟩
  intro v
  let a:E:=WithLp.toLp 2 v
  have h:=mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=RModel) y td bj a
  change mfderiv NativeSpaceTimeModel RModel (t∘back) y a=dt (J a) at h
  have fd':fderiv ℝ (fun v:E=>m*axisRead 0 v) y=m • axisRead 0:=(m • axisRead 0:E→L[ℝ]ℝ).hasFDerivAt.fderiv
  rw [mfderiv_eq_fderiv,timeEq,fd'] at h
  change m*(v 0)=dt (J a) at h
  change dt (m⁻¹ • J a)=v 0
  let dτ : E →L[ℝ] ℝ := dt
  let v₀ : E := J a
  change dτ (m⁻¹ • v₀)=v 0
  have hx' : m*(v 0)=dτ v₀ := h
  rw [dτ.map_smul,smul_eq_mul,←hx',←mul_assoc,inv_mul_cancel₀ (show m≠0 from mp.ne'),one_mul]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_raw_inverse_polar_differential_of_the_ADM_development_itself_carries_the_normalized_original_Killing_generator_and_the_same_section_time_covector_without_any_frame_or_gauge_choice
