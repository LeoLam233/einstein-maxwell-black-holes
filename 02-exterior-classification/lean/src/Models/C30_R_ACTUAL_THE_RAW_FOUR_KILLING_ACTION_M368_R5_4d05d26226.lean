import TOD2_C30R_ACTUAL_THE_SAME_DIMENSIONFUL_ROTATIONAL_SHIFT_AND_HARMONIC_SHELL_GRAM_RECOVER_THE_WHOLE_FOUR_METRIC_IN_THE_GENUINE_MASS_RESCALED_POLAR_DIFFERENTIAL_WITH_THE_TRUE_TIME_AZIMUTH_CROSS_TERM_M363
import TOD2_C30R_ACTUAL_THE_GENUINE_MASS_SCALED_POLAR_BACK_MAP_HAS_ITS_FULL_SIGNED_SPATIAL_JACOBIAN_AND_THE_ACTUAL_PHYSICAL_HODGE_ORIENTATION_IS_POSITIVE_ON_THE_WHOLE_NONPOLAR_ROOM_WITHOUT_NONZERO_FIELDS_M364
import TOD2_C30R_ACTUAL_THE_ONE_GENUINE_SPATIAL_DEVELOPMENT_AND_ORIGINAL_KILLING_SECTION_SUPPLY_ALL_TANGENT_PAIRINGS_OF_THE_PHYSICAL_CYLINDER_METRIC_AND_ITS_TRUE_SHIFT_WITHOUT_A_SECOND_REGISTERED_NORMAL_M365
import TOD2_C30R_ACTUAL_THE_ENTIRE_REAL_STATIONARY_ACTION_ON_THE_GENUINE_POLAR_SECTION_DIFFERENTIATES_INTO_ITS_ONE_ORIGINAL_KILLING_COLUMN_AND_ALL_THREE_TRUE_SECTION_COLUMNS_AND_PRESERVES_THE_FULL_TRANSFORMED_METRIC_M366_R2
import TOD2_C30R_ACTUAL_THE_ORIGINAL_RAW_INVERSE_KERR_POLAR_CHART_IS_THE_TRUE_STATIONARY_FLOW_OF_THE_SAME_DIMENSIONFUL_DEVELOPED_SECTION_AS_AN_OPEN_GERM_AT_EVERY_NONPOLAR_POINT_M367

/-! Pull the ten physical metric coefficients through the actual inverse polar chart. None of the timelike, mixed, angular or radial entries of a candidate KN metric is passed in as a four-dimensional recognition hypothesis. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric StationaryTransform StationaryRotation Tod4 ChartCovariance SpatialChartCovariance SpinEnd SpinClifford RestHarmonic PairedGeometry KNConverse Inverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_genuine_original_back_chart_of_the_physical_round_branch_has_the_full_Kerr_cylinder_metric_at_any_nonpolar_event_for_every_pair_of_original_coordinate_velocities
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d a β:ℝ) (mp:0<D.sameADMMass) (dn:0≤d) (par:d^2+a^2+β^2=1) (pm:P.M=D.sameADMMass)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (p b N:OrbitSpace H.flow H.outside→ℝ) (source:∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧ dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q))
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (y:E) (rd:d<axisRead 1 y-1) (ang:axisRead 2 y∈Ioo 0 Real.pi):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let m:=D.sameADMMass
    let k:=actualRoundLapseScale d
    let l:=m*k
    let κ:=fun q=>(σ q).val
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T:=fun z:M=>D.a⁻¹ • H.T z
    let u:=fun q=>Real.log (p q+N q)
    let X:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) g T (u∘e.symm)
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d 0 R.symm o Q σ
    let B:=raw∘knActualQToShiftedCartesian P∘knActualUnitPolarToNativeQ m
    let z:=restActualGraphProjection y
    let N₀:=knActualUnitRoundLapse d (z 0)
    let J:=mfderiv NativeSpaceTimeModel STModel B y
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
    ∀v w:Inverse.V4,
      g (B y) (J (WithLp.toLp 2 v)) (J (WithLp.toLp 2 w))=
        m^2*(-N₀^2*v 0*w 0+(v 1/N₀)*(w 1/N₀)+dot3 (actualRoundCylAngularVelocity a (z 1) (z 2) v) (actualRoundCylAngularVelocity a (z 1) (z 2) w)):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro m k l κ g T u X raw B z N₀ J marked smooth ei ac ai met cost native rot tim v w
  let rad:=knActualUnitRoundConeRadius d (z 0)
  let ρ:=l*rad
  let f:=fun j:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d j)
  let a₀:=κ∘e.symm
  let s:=a₀∘f
  let b₀:=fun h:E=>H.flow.eval ((m/D.a)*h 0) (s (restActualGraphProjection h))
  have kp:0<k:=actual_round_lapse_scale_positive d
  have lp:0<l:=mul_pos mp kp
  have dz:d<z 0-1:=rd
  have np:0<N₀:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d (z 0) dn dz).1
  have rad':ρ=m*((z 0-1)+N₀):=by
    change (m*k)*((z 0-1+N₀)/k)=_
    field_simp [kp.ne']
  have inner:m*d<ρ:=by rw [rad'];exact mul_lt_mul_of_pos_left (dz.trans (lt_add_of_pos_right _ np)) mp
  have rp:0<ρ:=(mul_nonneg mp.le dn).trans_lt inner
  obtain ⟨cmp,oval⟩:=kn_actual_the_true_inverse_Kerr_polar_chart_is_exactly_the_genuine_Killing_action_on_the_same_ADM_scaled_spatial_development_and_the_chosen_original_section_on_a_full_germ_of_each_interior_polar_event H D P d mp dn pm c R o Q e full σ sec p N source y rd ang marked
  have gl:B=ᶠ[𝓝 y]b₀:=cmp
  obtain ⟨hy,_,pQ,NQ⟩:=oval.self_of_nhds
  let t:=f z
  let q:=e.symm t
  let S:=mfderiv NativeSpaceModel STModel a₀ t
  have shape:t=c+ρ • R (WithLp.toLp 2 (actualRoundAngularPoint (z 1) (z 2))):=by
    have cv:knActualDimensionlessConePolarVector d z=rad • WithLp.toLp 2 (actualRoundAngularPoint (z 1) (z 2)):=by apply PiLp.ext;intro i;rfl
    change c+l • R (knActualDimensionlessConePolarVector d z)=_
    rw [cv,map_smul,smul_smul]
  have turn:=rot ρ (z 1) (z 2) inner
  dsimp only at turn
  rw [←shape] at turn
  obtain ⟨dist',bz,xz⟩:=turn
  have pq:p q=z 0-1:=pQ
  have nq:N q=N₀:=NQ
  have om:ρ=m*Real.exp (u q):=by
    change ρ=m*Real.exp (Real.log (p q+N q))
    rw [Real.exp_log (add_pos (source q).1 (source q).2.1),pq,nq,rad']
  have gr:=native t hy
  rw [dist'] at gr
  have ks:ContMDiff CutModel STModel ∞ κ:=contMDiff_subtype_val.comp smooth
  obtain ⟨gS,gX⟩:=kn_actual_the_native_cartesian_section_of_the_genuine_mass_shell_reads_the_same_unscaled_physical_three_metric_and_Killing_shift_on_every_actual_space_tangent_not_only_in_the_chosen_orthogonal_frame C κ g T e t hy ks ei ac ai met u m ρ rp om (cost q).1 (cost q).2.1 (cost q).2.2 gr
  have sym(v₁ v₂:TVec (κ q)):g (κ q) v₁ v₂=g (κ q) v₂ v₁:=by
    let x:=κ q
    let dt:=mfderiv STModel RModel (actualRecoveryOriginalSectionClock H D σ) x
    let δ:=Complex.normSq (chiAngle ((1-knActualRawPhysicalMarkedErnst H D x)/2) (Real.pi/2))
    let A:=knActualOriginalSectionRankCLM (T x) (knActualOriginalSectionPrimitiveCLM (H.g x) (T x) dt δ) δ
    change δ*H.g x (A v₁) (A v₂)=δ*H.g x (A v₂) (A v₁)
    exact congrArg (fun b:ℝ=>δ*b) (actualMetric_symmetry H.g H.lorentz x (A v₁) (A v₂))
  have tt:g (κ q) (T (κ q)) (T (κ q))=1-(z 0-1)^2-(-a*Real.cos (z 1))^2-β^2:=by rw [tim,pq,bz]
  have cyl:=kn_actual_the_one_angular_Kerr_shift_true_spatial_mass_Gram_and_original_Killing_norm_recover_every_component_of_the_transformed_four_metric_in_the_same_mass_normalized_polar_differential
    (g (κ q)) (T (κ q)) S R (X t) z m k a d β mp kp dn dz par gS gX (fun a=>sym (S a) (T (κ q))) xz tt v w
  have aa:MDifferentiableAt NativeSpaceModel STModel a₀ t:=(ks.contMDiffAt.comp t (ei.contMDiffAt (e.open_target.mem_nhds hy))).mdifferentiableAt (by simp)
  obtain ⟨fd,fv,_⟩:=kn_actual_explicit_mass_scaled_nonpolar_development_has_its_true_signed_spatial_determinant_from_the_one_physical_rotation_three_angular_columns_and_radial_lapse c z R l d dn dz
  have sd:MDifferentiableAt NativeSpaceModel STModel s z:=aa.comp z fd.mdifferentiableAt
  have clock:=kn_actual_the_full_polar_chart_of_the_original_stationary_section_pulls_its_own_transformed_metric_back_to_the_zero_slice_physical_tensor_and_its_one_Killing_column_at_every_time H D σ s (m/D.a) y sd (σ q).property smooth (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  let Z:=fun j:Inverse.V4=>WithLp.toLp 2 (![j 1,j 2,j 3]:Tangent)
  have spatial(v':Inverse.V4):restActualGraphProjection (WithLp.toLp 2 v')=Z v':=by
    apply PiLp.ext;intro i;fin_cases i <;> rfl
  let T₀ : E := H.T (κ q)
  let T₁ : E := T (κ q)
  let Js : SpaceModel →L[ℝ] E := mfderiv NativeSpaceModel STModel s z
  let Ja : SpaceModel →L[ℝ] E := S
  let Avel := fun v' : Inverse.V4 => ((m/D.a)*v' 0) • T₀ +
    Js (restActualGraphProjection (WithLp.toLp 2 v'))
  let Bvel := fun v' : Inverse.V4 => (m*v' 0) • T₁ +
    Ja (l • R (knActualDimensionlessPolarVelocity d z (Z v')))
  have reading(v':Inverse.V4): Avel v' = Bvel v' := by
    have j:=mfderiv_comp_apply (I:=NativeSpaceModel) (I':=NativeSpaceModel) (I'':=STModel) z aa fd.mdifferentiableAt (Z v')
    let Jf : SpaceModel →L[ℝ] SpaceModel := mfderiv NativeSpaceModel NativeSpaceModel f z
    have fj : Jf = fderiv ℝ f z := mfderiv_eq_fderiv
    have jy : Jf (Z v') = l • R (knActualDimensionlessPolarVelocity d z (Z v')) :=
      (congrArg (fun L : SpaceModel →L[ℝ] SpaceModel => L (Z v')) fj).trans (fv (Z v'))
    have jt : Js (Z v') = Ja (Jf (Z v')) := j
    have js : Js (Z v') = Ja (l • R (knActualDimensionlessPolarVelocity d z (Z v'))) :=
      jt.trans (congrArg Ja jy)
    have tm:((m/D.a)*v' 0) • T₀ = (m*v' 0) • T₁ := by
      change ((m/D.a)*v' 0) • T₀ = (m*v' 0) • D.a⁻¹ • T₀
      rw [smul_smul,show (m/D.a)*v' 0=m*v' 0*D.a⁻¹ by ring]
    change ((m/D.a)*v' 0) • T₀ + Js (restActualGraphProjection (WithLp.toLp 2 v')) =
      (m*v' 0) • T₁ + Ja (l • R (knActualDimensionlessPolarVelocity d z (Z v')))
    rw [spatial]
    exact congrArg₂ (·+·) tm js
  let Dback : E →L[ℝ] E := mfderiv NativeSpaceTimeModel STModel B y
  let Dflow : E →L[ℝ] E := mfderiv NativeSpaceTimeModel STModel b₀ y
  have jetEq : Dback = Dflow := by
    have e := Filter.EventuallyEq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel) gl
    have cv : ((tangentSpaceCast STModel (b₀ y) (B y)).toContinuousLinearMap : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := rfl
    change Dback = (tangentSpaceCast STModel (b₀ y) (B y)).toContinuousLinearMap.comp Dflow at e
    rw [cv] at e
    have hid : (ContinuousLinearMap.id ℝ E).comp Dflow = Dflow := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    exact e.trans hid
  let v' : E := WithLp.toLp 2 v
  let w' : E := WithLp.toLp 2 w
  change g (B y) (Dback v') (Dback w')=_
  calc
    _=g (b₀ y) (Dflow v') (Dflow w') :=
      congrArg₂ (fun (x:M) (J:E→L[ℝ]E)=>g x (J v') (J w')) gl.self_of_nhds jetEq
    _=g (κ q) (Avel v) (Avel w) := clock
    _=g (κ q) (Bvel v) (Bvel w) := congrArg₂ (fun a b:E=>g (κ q) a b) (reading v) (reading w)
    _=_ := cyl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_original_back_chart_of_the_physical_round_branch_has_the_full_Kerr_cylinder_metric_at_any_nonpolar_event_for_every_pair_of_original_coordinate_velocities
