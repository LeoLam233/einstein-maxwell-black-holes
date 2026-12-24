import TOD2_C30R_ACTUAL_THE_RAW_FOUR_DIMENSIONAL_INVERSE_POLAR_CHART_READS_ALL_TEN_TRANSFORMED_KERR_METRIC_COMPONENTS_FROM_THE_SAME_TRUE_SECTION_GRAM_MIXED_ERGO_POTENTIAL_AND_ORIGINAL_KILLING_ACTION_M368_R5
import TOD2_C30R_ACTUAL_THE_REAL_PROJECTIVE_PRIMITIVE_IN_THE_SAME_KILLING_POLAR_CHART_AND_ALL_TEN_COMPONENTS_OF_THE_ORIGINAL_KERR_METRIC_FOLLOW_FROM_ITS_TRUE_TRANSFORMED_CYLINDER_AND_CLOCK_M338
import TOD2_C30R_ACTUAL_THE_SINGLE_SIGNED_DEVELOPED_SHELL_AND_ITS_ORIGINAL_STATIONARY_SECTION_FIX_THE_PHYSICAL_ERNST_AND_BOTH_UNPHASED_COULOMB_POTENTIALS_IN_THE_ACTUAL_INVERSE_POLAR_CHART_M369
import TOD2_C30R_ACTUAL_THE_DIMENSIONFUL_DIFFERENTIAL_OF_THE_GENUINE_INVERSE_POLAR_CHART_HAS_THE_ORIGINAL_UNIT_KILLING_COLUMN_AND_THE_UNIT_MARKED_CLOCK_ON_EVERY_VELOCITY_M370_R5
import TOD2_FORWARD_KN_ACTUAL_THE_STRICT_LAPSE_OF_ONE_ORIGINAL_MAXIMAL_SECTION_PAYS_THE_PROJECTIVE_DENOMINATORS_ON_THE_WHOLE_TRUE_DOC_FOR_EVERY_LATER_HORIZONTAL_GRAPH_AND_NORMALIZATION_M86

/-! Recover the original dimensional Lorentz metric in the physical chart, not just the conformally transformed cylinder. The only Jacobian is the derivative of the inverse KN coordinate map constructed on the original DOC. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric StationaryTransform StationaryRotation Tod4 ChartCovariance SpatialChartCovariance SpinEnd SpinClifford RestHarmonic PairedGeometry KNConverse Inverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_original_metric_before_any_stationary_transform_and_its_one_true_rank_primitive_equal_the_Kerr_Newman_metric_and_primitive_on_every_pair_of_tangents_in_the_actual_inverse_polar_chart
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d a β:ℝ) (mp:0<D.sameADMMass) (dn:0≤d) (par:d^2+a^2+β^2=1) (pm:P.M=D.sameADMMass)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (σo:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (no:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val)
    (un:∀q,H.g (σo q).val (no q) (no q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (no q))∈Ioo (0:ℝ) 1)
    (N:OrbitSpace H.flow H.outside→ℝ) (Q₀:ℂ)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (y:E) (rd:d<axisRead 1 y-1) (ang:axisRead 2 y∈Ioo 0 Real.pi):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let p:=knActualPhysicalOriginalRadialPotential H D
    let b:=fun q=>(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).im
    let m:=D.sameADMMass
    let k:=actualRoundLapseScale d
    let l:=m*k
    let κ:=fun q=>(σ q).val
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T : M→E := fun z:M=>D.a⁻¹ • (H.T z:E)
    let u:=fun q=>Real.log (p q+N q)
    let X:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) g T (u∘e.symm)
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d 0 R.symm o Q σ
    let B:=raw∘knActualQToShiftedCartesian P∘knActualUnitPolarToNativeQ m
    let z:=restActualGraphProjection y
    let N₀:=knActualUnitRoundLapse d (z 0)
    let J:=mfderiv NativeSpaceTimeModel STModel B y
    let x:=B y
    let r:=z 0
    let θ:=z 1
    let U:=fun w:M=>(1-knActualRawPhysicalMarkedErnst H D w)/2
    let δ:=Complex.normSq (chiAngle (U x) (Real.pi/2))
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let j:=knActualUnitDevelopedPhysicalPolarDifferential m J
    let W : E→L[ℝ]ℝ := knActualOriginalSectionPrimitiveCLM (H.g x) (T x) dt δ
    (∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧ dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q)) →
    (∀w∈H.outside,U w≠0 ∧ knActualOriginalCoulombPotentialAt H D w/U w=Q₀) →
    (∀q,e q=c+l • (Q q).val) → ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
    (∀q,ContMDiffAt NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q q)) →
    (∀q ξ,C.metric q ξ=restMassActualNativeSpatialSectionPull (κ∘(C.chart q).symm) g ξ) →
    (∀q,let η:=fun w=>g w (T w)
        let v:=C.chart q q
        let hh:=C.metric q v
        (∀i j,hh i j=hh j i) ∧ (∀j:Tangent,j≠0→0<spinPhysicalQuadratic hh j) ∧
        sq3 ((actualSpinFrame hh).transpose *ᵥ knActualNativeMapOneform (κ∘(C.chart q).symm) η v)≤1) →
    (∀t∈e.target,let q:=e.symm t
        let j:=actualChartJacobian (C.chart q∘e.symm) t
        j.transpose*C.metric q (C.chart q q)*j=(m^2/dist t c^2) • (1:SpinRealMatrix)) →
    (∀ρ θ φ:ℝ,m*d<ρ→let t:=c+ρ • R (WithLp.toLp 2 (actualRoundAngularPoint θ φ))
        dist t c=ρ ∧ b (e.symm t)= -a*Real.cos θ ∧
        m • X t=ρ • R (WithLp.toLp 2 ((-a) • actualRoundAngularPhi θ φ))) →
    (∀q,g (κ q) (T (κ q)) (T (κ q))=1-(p q)^2-(b q)^2-β^2) →
    (∀v,W (j v)=fiberW r a (Real.cos θ) (Real.sin θ) v) ∧
    (∀v,j (invCylinder r a (Real.cos θ) (Real.sin θ) v)=j v-W (j v) • T x) ∧
    (∀v w,H.g x (j v) (j w)=knMetric (N₀^2) r a (Real.cos θ) (Real.sin θ) v w) ∧
      ∀v w:Inverse.V4,H.g x (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=
        m^2*knMetric (N₀^2) r a (Real.cos θ) (Real.sin θ) v w:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro p b m k l κ g T u X raw B z N₀ J x r θ U δ dt j W src charge marked smooth ei ac ai met cost native rot tim
  have mn:m≠0:=mp.ne'
  have rp:0<r:=by change 0<axisRead 1 y;linarith only [rd,dn]
  have np:0<N₀:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d r dn rd).1
  have raw_cyl:=kn_actual_the_genuine_original_back_chart_of_the_physical_round_branch_has_the_full_Kerr_cylinder_metric_at_any_nonpolar_event_for_every_pair_of_original_coordinate_velocities H D P d a β mp dn par pm c R o Q e full σ sec p b N src C y rd ang marked smooth ei ac ai met cost native rot tim
  have signed(ρ h φ:ℝ)(gt:m*d<ρ):b (e.symm (c+ρ • R (WithLp.toLp 2 (actualRoundAngularPoint h φ))))= -a*Real.cos h:=(rot ρ h φ gt).2.1
  have dscale:δ=Dscale r a (Real.cos θ):=(kn_actual_the_true_inverse_four_polar_chart_and_a_single_physical_shell_handedness_register_the_actual_original_Ernst_denominator_and_both_unphased_electromagnetic_potential_slots_everywhere_on_the_true_nonpolar_exterior H D P d a mp dn pm c R o Q e full σ sec N Q₀ y rd ang src marked signed charge).2.2
  obtain ⟨_,jt,jc⟩:=kn_actual_the_raw_inverse_polar_differential_of_the_ADM_development_itself_carries_the_normalized_original_Killing_generator_and_the_same_section_time_covector_without_any_frame_or_gauge_choice H D P d mp dn pm c R o Q e full σ sec p N src y rd ang marked smooth ei
  have live:x∈H.outside:=(knActualRawPolarSectionPointInDOC H D P d 0 R.symm o Q σ y).property
  have safe:= (kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os no un la x live).1
  have gram:H.g x (T x) (T x)=D.a⁻¹^2*H.g x (H.T x) (H.T x):=by
    change H.g x (D.a⁻¹ • H.T x) (D.a⁻¹ • H.T x)=_
    rw [(H.g x (D.a⁻¹ • H.T x)).map_smul,(H.g x).map_smul]
    change D.a⁻¹*(D.a⁻¹*H.g x (H.T x) (H.T x))=_
    ring
  have qz:1+H.g x (T x) (T x)≠0:=by rw [gram];exact (show 0<1+D.a⁻¹^2*H.g x (H.T x) (H.T x) by simpa only [sub_neg_eq_add] using safe).ne'
  let cyl:=fun v w:Inverse.V4=> -N₀^2*v 0*w 0+(v 1/N₀)*(w 1/N₀)+dot3 (actualRoundCylAngularVelocity a θ (z 2) v) (actualRoundCylAngularVelocity a θ (z 2) w)
  have unit(v w:Inverse.V4):g x (j v) (j w)=cyl v w:=by
    change g x (m⁻¹ • J (WithLp.toLp 2 v)) (m⁻¹ • J (WithLp.toLp 2 w))=_
    rw [(g x (m⁻¹ • J (WithLp.toLp 2 v))).map_smul,(g x).map_smul]
    change m⁻¹*(m⁻¹*g x (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w)))=cyl v w
    have h:g x (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=m^2*cyl v w:=raw_cyl v w
    rw [h]
    calc _=(m⁻¹*m)^2*cyl v w:=by ring
         _=_:=by rw [inv_mul_cancel₀ mn,one_pow,one_mul]
  have con(v w:Inverse.V4):knActualOriginalSectionTransformedMetricCLM (H.g x) (T x) dt (Dscale r a (Real.cos θ)) (j v) (j w)=cyl v w:=by
    rw [←dscale]
    exact unit v w
  obtain ⟨wrow,invrow,old⟩:=kn_actual_the_physical_unit_mass_polar_velocity_of_the_true_transformed_metric_has_the_Kerr_primitive_and_the_full_original_Kerr_metric_without_an_additional_primitive_or_inverse_metric_reading (H.g x) (T x) dt j r a θ (z 2) N₀ rp np (actualMetric_symmetry H.g H.lorentz x) qz jt jc con
  have we:W=knActualOriginalSectionPrimitiveCLM (H.g x) (T x) dt (Dscale r a (Real.cos θ)):=congrArg (knActualOriginalSectionPrimitiveCLM (H.g x) (T x) dt) dscale
  refine ⟨(we.symm ▸ wrow),(we.symm ▸ invrow),old,?_⟩
  have factor(v:Inverse.V4):J (WithLp.toLp 2 v)=m • j v:=by
    change J (WithLp.toLp 2 v)=m • m⁻¹ • J (WithLp.toLp 2 v)
    rw [smul_smul,mul_inv_cancel₀ mn,one_smul]
  intro v w
  let gOld : ChartBilinear := H.g x
  have dbl (v w:E) : gOld (m • v) (m • w)=m^2*gOld v w := by
    rw [(gOld (m • v)).map_smul,gOld.map_smul]
    change m*(m*gOld v w)=_
    ring
  change gOld (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=_
  calc
    _=gOld (m • j v) (m • j w) := congrArg₂ (fun a b:E=>gOld a b) (factor v) (factor w)
    _=m^2*gOld (j v) (j w) := dbl _ _
    _=_ := congrArg (fun x:ℝ=>m^2*x) (old v w)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_metric_before_any_stationary_transform_and_its_one_true_rank_primitive_equal_the_Kerr_Newman_metric_and_primitive_on_every_pair_of_tangents_in_the_actual_inverse_polar_chart
