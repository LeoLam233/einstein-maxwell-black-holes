import TOD2_C30R_ACTUAL_THE_TIME_COMPONENT_OF_THE_TRUE_GLOBAL_TRANSFORMED_METRIC_AND_THE_UNPHASED_CHARGE_RATIO_ARE_FORCED_BY_THE_REAL_NORMALIZED_KILLING_COLUMN_AND_BOTH_SIGNED_ADM_FLUXES_THROUGH_EVERY_ERGOSURFACE_M362
import TOD2_C30R_ACTUAL_THE_RAW_FOUR_DIMENSIONAL_INVERSE_POLAR_CHART_READS_ALL_TEN_TRANSFORMED_KERR_METRIC_COMPONENTS_FROM_THE_SAME_TRUE_SECTION_GRAM_MIXED_ERGO_POTENTIAL_AND_ORIGINAL_KILLING_ACTION_M368_R5
import TOD2_C30R_ACTUAL_THE_ORIGINAL_TRANSFORMED_MAXWELL_FIELDS_IN_THE_SAME_GENUINE_MASS_NORMALIZED_POLAR_BACK_CHART_HAVE_THE_FIRST_FIELD_ZERO_AND_THE_SECOND_EXACTLY_DR_WEDGE_DT_WITHOUT_AN_AUXILIARY_PHASE_OR_TETRAD_M343
import TOD2_C30R_ACTUAL_THE_UNTRANSFORMED_ORIGINAL_SPACETIME_METRIC_AND_ITS_TRUE_RANK_ONE_PRIMITIVE_EQUAL_THE_FULL_KERR_NEWMAN_POLAR_TENSORS_ON_EVERY_GENUINE_NONPOLAR_EVENT_AND_ALL_ORIGINAL_TANGENTS_M371_R3
import TOD2_C30R_ACTUAL_THE_SAME_PHYSICAL_SECOND_ELECTRIC_FIELD_AND_METRIC_ON_THE_GENUINE_KILLING_POLAR_CHART_FIX_ALL_SIXTEEN_COMPLEX_MAXWELL_SLOTS_WITH_THE_ORIGINAL_ADM_MASS_AND_THE_TRUE_SPACETIME_HODGE_M375_R3
import TOD2_C30R_ACTUAL_THE_PHYSICAL_UNPHASED_DYONIC_MAXWELL_AND_ITS_CHOSEN_HODGE_IN_THE_ACTUAL_KERR_POLAR_CHART_ARE_RECOVERED_WITH_THEIR_TWO_ORIGINAL_SIGNED_ADM_FLUXES_AND_WITHOUT_DIVIDING_BY_CHARGE_M372_R2

/-! Both original physical fields on the actual inverse chart of the same ADM development. The signed orbit rotation, the true spatial Gram, and the Dirac zero measurements are the only local field data. -/
namespace EMClassification.Tod3.Recovery
open SpatialChartCovariance
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic Inverse StationaryTransform StationaryRotation StationaryRicci ChartCovariance KNConverse ConverseGlue
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
private def KnActualOriginalSamePhysicalRoundBackchartFieldConclusion
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K₀ q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0 ∧ (slots q).magnetic=0)

    (mp:0<D.sameADMMass) (sA:ℝ) (sc:D.cutRadius<sA) (sp:0<sA)
    (a d ε:ℝ) (a0:0≤a) (dn:0≤d) (hand:ε=1 ∨ ε= -1)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (fr:(actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε)
    (o:OrbitSpace H.flow H.outside) (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (N:OrbitSpace H.flow H.outside→ℝ) : Prop :=
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let m:=D.sameADMMass
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation sA
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation sA
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(m:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    let p:=knActualPhysicalOriginalRadialPotential H D
    let b:=fun q=>(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).im
    let l:=m*actualRoundLapseScale d
    let κ:=fun q=>(σ q).val
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T:=fun w:M=>D.a⁻¹ • H.T w
    let u:=fun q=>Real.log (p q+N q)
    let Xg:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) g T (u∘e.symm)
    let B₀:=actualOrientedDual D.orientation H.g H.F
    (∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧ dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q)) →
    (∀q,e q=c+l • (Q q).val) → ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀t∈e.target,restMassActualNativeSectionPointSign H D.orientation (κ∘e.symm) t=ε) →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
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
        m • Xg t=ρ • R (WithLp.toLp 2 ((-a) • actualRoundAngularPhi θ φ))) →

    ∀unit:d^2+a^2+β^2=1,
      let k:=knActualRoundParameters m a β d mp a0 unit
      let par:=k.toPhysicalConverse
      let label:=knActualDevelopedLabelsToPhysicalCartesian m (actualRoundLapseScale d) d 0 R.symm
      let back:=knActualOriginalRawFlowAndRoundSection H τ D d 0 R.symm o Q σ∘knActualQToShiftedCartesian par∘knActualUnitPolarToNativeQ m
      ∀K:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen par:Set E),
        (∀q t,K.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (label (Q q).val)) →
        ∀z:knActualNativeQRoom (knExteriorOpenRadial par),
          let y:=knActualNativeQToUnitPolar m z.val
          let J:=mfderiv NativeSpaceTimeModel STModel back y
          let r:=axisRead 1 y
          let η:=axisRead 2 y
          let Δ:=(knActualUnitRoundLapse d r)^2
          ∀v w:E,H.g (back y) (J v) (J w)=m^2*knMetric Δ r a (Real.cos η) (Real.sin η) v.ofLp w.ofLp ∧
            (m⁻¹:ℂ)*knActualIntrinsicComplexPairRead (H.F (back y),B₀ (back y)) (J v) (J w)=charge*(knU r a (Real.cos η))^2*knWedges r a (Real.sin η) v.ofLp w.ofLp

theorem kn_actual_the_genuine_raw_nonpolar_chart_of_the_single_round_development_and_the_original_ADM_magnetic_axis_recover_all_ten_original_metric_slots_and_both_real_unphased_Maxwell_tensors_on_every_polar_velocity_pair
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K₀ q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0 ∧ (slots q).magnetic=0)

    (mp:0<D.sameADMMass) (sA:ℝ) (sc:D.cutRadius<sA) (sp:0<sA)
    (a d ε:ℝ) (a0:0≤a) (dn:0≤d) (hand:ε=1 ∨ ε= -1)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (fr:(actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε)
    (o:OrbitSpace H.flow H.outside) (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (N:OrbitSpace H.flow H.outside→ℝ) :
    KnActualOriginalSamePhysicalRoundBackchartFieldConclusion H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero mp sA sc sp a d ε a0 dn hand c R fr o Q e full N := by
  unfold KnActualOriginalSamePhysicalRoundBackchartFieldConclusion
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro m far Qe Qm charge β p b l κ g T u Xg B₀ src marked ss ei ec ic pos phase metric cost gram spin unit k par label back K clock z y J r η Δ
  have rr:outer par<axisRead 1 z.val:=z.property.1
  rw [k.actual_converse_has_published_root,(kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin m a β d mp a0 dn unit).1] at rr
  have rd:d<axisRead 1 y-1:=by
    have hv:1+d<axisRead 1 z.val/m:=(lt_div_iff₀ mp).mpr (by linarith only [rr,mul_comm (1+d) m,mul_add m 1 d,mul_one m])
    change d<axisRead 1 z.val/m-1
    linarith only [hv]
  have ang:axisRead 2 y∈Ioo 0 Real.pi:=by
    change 0<Real.arccos (-axisRead 2 z.val) ∧ Real.arccos (-axisRead 2 z.val)<Real.pi
    exact ⟨Real.arccos_pos.mpr (by linarith only [z.property.2.1]),Real.arccos_lt_pi.mpr (by linarith only [z.property.2.2])⟩
  let v₀:=restActualGraphProjection y
  let N₀:=knActualUnitRoundLapse d r
  have ns:0<N₀:=(kn_actual_explicit_radius_lapse_and_parallel_electric_log_have_their_same_actual_radial_derivatives d r dn rd).1
  have sθ:0<Real.sin η:=Real.sin_pos_of_pos_of_lt_pi ang.1 ang.2
  let U:=fun w:M=>(1-knActualRawPhysicalMarkedErnst H D w)/2
  have physical:=kn_actual_the_same_two_original_ADM_fluxes_and_true_zero_Dirac_Maxwell_field_compute_the_time_time_slot_of_the_physical_transformed_spacetime_everywhere_on_the_DOC_including_the_ergosurface H D mp sA sc sp σo σ os sec n un la C θ slots K₀ E₁ X db b₀ source (fun q=>⟨(zero q).1,(zero q).2.1⟩) ss
  have cq(w:M)(hw:w∈H.outside):U w≠0 ∧ knActualOriginalCoulombPotentialAt H D w/U w=charge:=by
    have safe:0<(U w).re:=(kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la w hw).2.1
    exact ⟨fun nz=>safe.ne' (congrArg Complex.re nz),(physical w hw).1⟩
  have tim(q):g (κ q) (T (κ q)) (T (κ q))=1-(p q)^2-(b q)^2-β^2:=by
    have pv:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (σ q)
    rw [sec] at pv
    change p q= -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (κ q))).re at pv
    rw [pv]
    exact (physical (κ q) (σ q).property).2
  have ac(q):ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q:=(ec q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q))
  have ai(q):ContMDiffAt NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q q):=(ic q).contMDiffAt ((C.chart q).open_target.mem_nhds ((C.chart q).map_source (C.memSource q)))
  let f:=fun v:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d v)
  let tr:=κ∘e.symm
  let s:=tr∘f
  let q:=e.symm (f v₀)
  obtain ⟨room,addr⟩:=kn_actual_the_true_inverse_Kerr_polar_chart_is_exactly_the_genuine_Killing_action_on_the_same_ADM_scaled_spatial_development_and_the_chosen_original_section_on_a_full_germ_of_each_interior_polar_event H D par d mp dn rfl c R o Q e full σ sec p N src y rd ang marked
  have gt:f v₀∈e.target:=addr.self_of_nhds.1
  have ts:ContMDiffAt NativeSpaceModel STModel ∞ tr (f v₀):= (contMDiff_subtype_val.comp ss).contMDiffAt.comp _ (ei.contMDiffAt (e.open_target.mem_nhds gt))
  have fs:= (kn_actual_explicit_mass_scaled_nonpolar_development_has_its_true_signed_spatial_determinant_from_the_one_physical_rotation_three_angular_columns_and_radial_lapse c v₀ R l d dn rd).1
  have ds:MDifferentiableAt NativeSpaceModel STModel s v₀:=(ts.mdifferentiableAt (by simp)).comp _ ((mdifferentiableAt_iff_differentiableAt).2 fs)
  have hand':restMassActualNativeSectionPointSign H D.orientation s v₀=1:=kn_actual_the_true_stationary_Killing_oriented_shell_section_in_the_one_mass_scaled_polar_chart_has_positive_original_spacetime_Hodge_sign_on_the_entire_off_axis_room_even_in_vacuum H D.orientation s tr c v₀ R l d ε (mul_pos mp (actual_round_lapse_scale_positive d)) dn rd ang hand fr ts Filter.EventuallyEq.rfl (pos _ gt)
  have atRoom:back=ᶠ[𝓝 y](fun h:E=>H.flow.eval ((m*D.a⁻¹)*h 0) (s (restActualGraphProjection h))):=by
    filter_upwards [room] with h old
    change back h=H.flow.eval ((m/D.a)*h 0) (s (restActualGraphProjection h)) at old
    have t : (m/D.a)*h 0 = (m*D.a⁻¹)*h 0 := congrArg (fun t:ℝ=>t*h 0) (div_eq_mul_inv m D.a)
    exact old.trans (congrArg (fun t:ℝ=>H.flow.eval t (s (restActualGraphProjection h))) t)
  have cm:=kn_actual_the_genuine_original_back_chart_of_the_physical_round_branch_has_the_full_Kerr_cylinder_metric_at_any_nonpolar_event_for_every_pair_of_original_coordinate_velocities H D par d a β mp dn unit rfl c R o Q e full σ sec p b N src C y rd ang marked ss ei ac ai metric cost gram spin tim
  let h₀ (v w:Inverse.V4):ℝ:= -N₀^2*v 0*w 0+(v 1/N₀)*(w 1/N₀)+dot3 (actualRoundCylAngularVelocity a η (v₀ 2) v) (actualRoundCylAngularVelocity a η (v₀ 2) w)
  have hh:=actual_round_transformed_metric_reads_cylinder N₀ a η (v₀ 2) h₀ (fun _ _=>rfl)
  have met(v w:E):g (back y) (J v) (J w)=m^2*cylinderMetric Δ a (Real.sin η) v.ofLp w.ofLp:=(cm v.ofLp w.ofLp).trans (congrArg (fun r':ℝ=>m^2*r') (hh v.ofLp w.ofLp))
  have elect:=(kn_actual_the_same_original_second_projective_Maxwell_field_in_the_actual_mass_normalized_inverse_polar_chart_is_dr_wedge_dt_in_all_sixteen_real_components_while_the_first_true_Maxwell_and_its_dual_vanish H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero mp a β d a0 dn unit 0 R.symm o Q N ss ec ic src K clock z).2.2.1
  have electric(v w:E):m⁻¹*(knActualGlobalOriginalHorizontalSecondFieldAt H D σ (back y)).1 (J v) (J w) =
      wedgeEval (fun v:Inverse.V4=>v 1) (fun v=>v 0) v.ofLp w.ofLp := by
    have e₀:m⁻¹*(knActualGlobalOriginalHorizontalSecondFieldAt H D σ (back y)).1 (J v) (J w) =
        axisRead 1 v*axisRead 0 w-axisRead 0 v*axisRead 1 w := elect v w
    exact e₀.trans (by simp [wedgeEval,axisRead] <;> ring)
  have fullF:=kn_actual_the_real_transformed_Maxwell_and_the_real_cylinder_metric_on_the_original_polar_flow_backchart_force_the_entire_complex_self_dual_reading_at_its_arbitrary_Killing_time_with_no_magnetic_model_input H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source m Δ a (Real.sin η) mp (sq_pos_of_pos ns).ne' sθ s q back y rfl ds hand' atRoom ss ec ic met electric
  obtain ⟨_,W,_,g₀⟩:=kn_actual_the_original_metric_before_any_stationary_transform_and_its_one_true_rank_primitive_equal_the_Kerr_Newman_metric_and_primitive_on_every_pair_of_tangents_in_the_actual_inverse_polar_chart H D par d a β mp dn unit rfl c R o Q e full σ sec σo os n un la N charge C y rd ang src cq marked ss ei ac ai metric cost gram spin tim
  have sign(ρ t φ:ℝ)(gt:m*d<ρ):b (e.symm (c+ρ • R (WithLp.toLp 2 (actualRoundAngularPoint t φ))))= -a*Real.cos t:=(spin ρ t φ gt).2.1
  have uz:=(kn_actual_the_true_inverse_four_polar_chart_and_a_single_physical_shell_handedness_register_the_actual_original_Ernst_denominator_and_both_unphased_electromagnetic_potential_slots_everywhere_on_the_true_nonpolar_exterior H D par d a mp dn rfl c R o Q e full σ sec N charge y rd ang src marked sign cq).1
  have doc:back y∈H.outside:=(knActualRawPolarSectionPointInDOC H D par d 0 R.symm o Q σ y).property
  have fields:=kn_actual_the_true_unphased_original_Maxwell_tensor_and_its_own_hodge_on_every_velocity_of_a_real_polar_event_have_the_Kerr_Newman_bivector_with_the_two_signed_original_ADM_charges_even_in_vacuum H τ D mp sA sc sp σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero (back y) doc J r a η (by linarith only [rd,dn]) phase ss ec ic uz W fullF
  intro v w
  exact ⟨g₀ v.ofLp w.ofLp,(fields v w).1⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_raw_nonpolar_chart_of_the_single_round_development_and_the_original_ADM_magnetic_axis_recover_all_ten_original_metric_slots_and_both_real_unphased_Maxwell_tensors_on_every_polar_velocity_pair
