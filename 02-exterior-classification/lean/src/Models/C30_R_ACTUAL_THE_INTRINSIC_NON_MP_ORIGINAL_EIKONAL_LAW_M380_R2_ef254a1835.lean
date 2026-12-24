import TOD2_C30R_ACTUAL_THE_ENTIRE_ORIGINAL_ROTATION_AND_MAGNETIC_ERNST_CONSTANT_IN_EACH_POSITIVE_PHYSICAL_SECTION_ROOM_ARE_FORCED_BY_THE_UNFOLDED_MAXWELL_AND_KOMAR_ROWS_OF_ITS_ONE_DIRAC_MARK_M274
import TOD2_C30R_ACTUAL_THE_ACTUAL_UNSCALED_HARMONIC_METRIC_AND_LOG_COVECTOR_TAILS_FORCE_THE_INTRINSIC_NON_MP_ROUND_SCALE_TO_BE_THE_SAME_ORIGINAL_ADM_MASS_IN_ANY_MOVING_SOURCE_CHART_M327
import TOD2_C30R_ACTUAL_THE_LOGARITHMIC_ADM_MONOPOLE_AND_UNSCALED_METRIC_DETERMINE_THE_FULL_ELECTRIC_FIRST_JET_AT_TRUE_INTERIOR_CONTACT_POINTS_WITHOUT_DIFFERENTIATING_ANY_END_EXPANSION_M379_R3
import TOD2_C30R_ACTUAL_THE_MOVING_ORIGINAL_END_SPHERES_READ_ALL_NINE_HORIZONTAL_SECTION_METRIC_ROWS_AT_THE_TRUE_ADM_MASS_AND_A_VANISHING_PHYSICAL_SHIFT_WITHOUT_INDEPENDENT_GRAPH_BOOST_CONTROLS_M358

/-! The genuine original ADM receipt calibrates the round length without
assuming a weighted derivative bound on the complex Ernst or Maxwell
potentials. The old scalar monopole is a value estimate. A real interior
contact in the same rescaled chart supplies its gradient, on the very
points at which the genuine covariant Gram converges. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry SwitchedFlux StationaryRotation StationaryRicci StationaryTransform KNConverse SpatialChartCovariance
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 22000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_intrinsic_non_MP_shell_length_is_the_measured_original_ADM_mass_from_the_actual_value_monopole_alone_and_the_genuine_same_point_horizontal_eikonal_energy
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (s:ℝ) (sc:D.cutRadius<s) (sp:0<s)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (ν:(q:OrbitSpace H.flow H.outside)→TVec (σ q).val)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ d:ℝ) (S₀:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (Ef X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (S₀ q) (K₀ q) (Ef q) (X q) (db q) (b₀ q))
    (dn:0≤d) (L:ℝ) (lp:0<L)
    (zero:∀q,defectQuadratic (S₀ q)=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (ν q) (D.a⁻¹ • H.T (κ q))
    let p:=knActualPhysicalOriginalRadialPotential H D
    let u:=fun q=>Real.log (p q+N q)
    let b:=fun q=>(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).im
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation s
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation s
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,met (κ q) (ν q) (ν q)= -1) →
    (∀q,∀v:TangentSpace CutModel q,met (κ q) (ν q) (mfderiv CutModel STModel κ q v)=0) → (∀q,0<N q) →
    (∀q,0<p q+N q ∧ p q^2-N q^2=d^2) →
    (∀q z,C.metric q z=knActualOriginalSectionIntrinsicMetric C κ met q z) →
    (∀q z,z∈(C.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q z) v) →
    (∀q,let z:=C.chart q q;∀i j,C.metric q z i j=C.metric q z j i) →
    (∀q,ContDiffOn ℝ ∞ (u ∘ (C.chart q).symm) (C.chart q).target) →
    (∀q y,y∈(C.chart q).target→(∑i:Ix3,normCutSpatialPartial (u∘(C.chart q).symm) y i*
      actualRecoveryGradient (C.metric q) (u∘(C.chart q).symm) y i)=L⁻¹^2) →
    L=D.sameADMMass:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N p u b far Qe Qm charge β phase ss ec ei unit orth np gap cm pos sy us energy
  obtain ⟨R,RP,e,tgt,_,inv,cut⟩:=rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart H τ D
  let ξ:=knActualOriginalSectionCovector C κ (fun z=>met z (D.a⁻¹ • H.T z))
  have cells:=kn_actual_the_original_Killing_and_Maxwell_fields_give_in_every_marked_physical_room_the_smooth_signed_angular_Ernst_scalar_its_true_shift_curl_and_its_constant_squared_norm_budget_before_a_round_orientation_is_selected H D mass s sc sp σo σ os sec n un la ν C orient θ d S₀ K₀ Ef X db b₀ source zero phase ss ec ei unit orth np gap cm pos
  have capped(q:OrbitSpace H.flow H.outside):
      sq3 ((actualSpinFrame (C.metric q (C.chart q q))).transpose *ᵥ ξ q (C.chart q q))≤1:=by
    obtain ⟨O,_,here,_,_,cell⟩:=cells q
    have one:=(cell _ here).2
    change (b ((C.chart q).symm (C.chart q q)))^2+sq3 ((actualSpinFrame (C.metric q (C.chart q q))).transpose *ᵥ ξ q (C.chart q q))=1-β^2-d^2 at one
    linarith only [one,sq_nonneg (b ((C.chart q).symm (C.chart q q))),sq_nonneg β,sq_nonneg d]
  let w:=fun y:SpaceModel=>e.symm y
  let J:=fun y=>actualChartJacobian ((C.chart (w y))∘e.symm) y
  let h:=fun y=>(J y).transpose*C.metric (w y) (C.chart (w y) (w y))*J y
  have metric(x:ℝ→SpaceModel)(rr:∀ᶠr:ℝ in atTop,‖x r‖=r):
      Tendsto (fun r:ℝ=>r^2 • h (x r)) atTop (𝓝 (D.sameADMMass^2 • (1:SpinRealMatrix))):=
    (kn_actual_every_sheet_of_moving_original_ADM_sphere_rays_reads_the_true_horizontal_section_Gram_at_its_measured_mass_scale_and_a_vanishing_genuine_shift_without_any_independent_height_or_boost_assumption H τ D mass σ sec C e R RP tgt cut x rr ss inv ec ei cm
      (fun q=>⟨sy q,pos q _ ((C.chart q).map_source (C.memSource q)),capped q⟩)).1
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let raw:=fun y:SpaceModel=> -(knActualOriginalReducedSecondPotential (far.ernst ψ) (restTimeWrittenSlice τ y)).re
  have registered(y:SpaceModel)(hy:y∈e.target):p (w y)=raw y:=by
    have yr:R<‖y‖:=(show y∈{v:SpaceModel|R<‖v‖} from tgt ▸ hy)
    have erl:=kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D y (RP.trans_lt yr)
    change -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D (D.product (0,e.symm y)).val)).re=
      -(knActualReducedErnstValueAt (far.ernst ψ (restTimeWrittenSlice τ y))).re
    apply congrArg (fun z:ℂ=> -(knActualReducedErnstValueAt z).re)
    rw [cut y hy]
    exact erl.symm
  have cone:=kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds H τ D mass s sc sp
  have vals(x:ℝ→SpaceModel)(rr:∀ᶠr:ℝ in atTop,‖x r‖=r):
      Tendsto (fun r:ℝ=>(u∘e.symm) (x r)-Real.log r) atTop (𝓝 (Real.log (D.sameADMMass⁻¹+D.sameADMMass⁻¹))):=by
    have pp:Tendsto (fun r:ℝ=>p (w (x r))/r) atTop (𝓝 D.sameADMMass⁻¹):=by
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      obtain ⟨B,bound⟩:=cone ε ep
      filter_upwards [rr,eventually_gt_atTop (max R B)] with r hr br
      have yr:R<‖x r‖:=by rw [hr];exact (le_max_left ..).trans_lt br
      have byR:B<‖x r‖:=by rw [hr];exact (le_max_right ..).trans_lt br
      have hx:x r∈e.target:=tgt.symm ▸ yr
      have cmp:=bound (x r) byR
      change |raw (x r)/‖x r‖-D.sameADMMass⁻¹|<ε at cmp
      rw [Real.dist_eq,registered _ hx]
      simpa only [hr] using cmp
    have dr:Tendsto (fun r:ℝ=>d/r) atTop (𝓝 0):=by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul d
    have nr:Tendsto (fun r:ℝ=>N (w (x r))/r) atTop (𝓝 D.sameADMMass⁻¹):=by
      have q:=((pp.pow 2).sub (dr.pow 2)).sqrt
      rw [zero_pow (by decide:2≠0),sub_zero,Real.sqrt_sq (inv_pos.mpr mass).le] at q
      apply q.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
      let z:=w (x r)
      change Real.sqrt ((p z/r)^2-(d/r)^2)=N z/r
      rw [div_pow,div_pow,←sub_div,show p z^2-d^2=N z^2 by linarith only [(gap z).2],
        Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq rp.le,Real.sqrt_sq (np z).le]
    have nn:0<D.sameADMMass⁻¹+D.sameADMMass⁻¹:=add_pos (inv_pos.mpr mass) (inv_pos.mpr mass)
    have logp:=(Real.continuousAt_log nn.ne').tendsto.comp (pp.add nr)
    apply logp.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    let z:=w (x r)
    change Real.log (p z/r+N z/r)=Real.log (p z+N z)-Real.log r
    rw [←add_div,Real.log_div (gap z).1.ne' rp.ne']
  have sm:∃B:ℝ,∀y:SpaceModel,B<‖y‖→DifferentiableAt ℝ (u∘e.symm) y:=by
    refine ⟨R,?_⟩
    intro y yr
    have hy:y∈e.target:=tgt.symm ▸ yr
    let z:=e.symm y
    let a:=C.chart z
    have zz:z∈a.source:=C.memSource z
    have Jd:DifferentiableAt ℝ (a∘e.symm) y:=(contMDiffAt_iff_contDiffAt.mp
      (((ec z).contMDiffAt (a.open_source.mem_nhds zz)).comp y (inv.contMDiffAt (e.open_target.mem_nhds hy)))).differentiableAt (by simp)
    have du:DifferentiableAt ℝ (u∘a.symm) (a z):=
      ((us z).contDiffAt (a.open_target.mem_nhds (a.map_source zz))).differentiableAt (by simp)
    have germ:=((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)).tendsto.eventually (a.open_source.mem_nhds zz))
    have same:(u∘e.symm)=ᶠ[𝓝 y]((u∘a.symm)∘(a∘e.symm)):=germ.mono (fun t ht=>by
      change u (e.symm t)=u (a.symm (a (e.symm t)));rw [a.left_inv ht])
    exact (du.comp y Jd).congr_of_eventuallyEq same
  obtain ⟨x,esc,gh,dx⟩:=kn_actual_the_exact_original_unscaled_logarithmic_end_values_and_moving_Gram_produce_actual_cofinal_contacts_with_the_full_first_jet_of_the_electric_log_potential_and_the_same_metric_at_those_identical_points
    (u∘e.symm) h _ _ sm vals metric
  have valid:∀ᶠr:ℝ in atTop,x r∈e.target:=(esc.eventually_gt_atTop R).mono (fun _ h=>tgt.symm ▸ h)
  exact kn_actual_a_genuine_original_end_chart_and_its_two_measured_tails_identify_the_intrinsic_cone_radius_scale_with_the_true_ADM_mass_without_a_moving_frame_registration C e x u D.sameADMMass L mass lp valid ec inv us energy gh dx

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_intrinsic_non_MP_shell_length_is_the_measured_original_ADM_mass_from_the_actual_value_monopole_alone_and_the_genuine_same_point_horizontal_eikonal_energy
