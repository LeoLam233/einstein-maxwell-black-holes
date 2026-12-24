import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213
import TOD2_FORWARD_KN_ACTUAL_ONLY_LOCAL_TRUE_NORMALIZED_POLAR_FORWARD_FIELDS_ARE_NEEDED_TO_RECOVER_THE_SAME_GLOBAL_PHYSICAL_CYLINDER_AND_ALL_HORIZON_PARAMETERS_M38
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_RAW_KILLING_FLOW_INVERSE_CHART_RETURNS_ITS_OWN_PHYSICAL_QUOTIENT_AND_ALL_NORMALIZED_POLAR_GERMS_BEFORE_ANY_MODEL_MATCH_M39
import TOD2_FORWARD_KN_ACTUAL_THE_GLOBAL_NATIVE_SECTION_CLOCK_OF_THE_TRUE_KILLING_BACK_MAP_EQUALS_THE_MASS_TIMES_THE_POLAR_TIME_COORDINATE_WITH_ALL_TANGENT_SLOTS_M40

/-! The sign in the physical second Maxwell field is essential. In old clock units it is dp∧dt, not its negative. The real inverse polar map has p=r−1 and t=Mτ, so the physically normalized two-form is precisely dr∧dτ including both off-diagonal signs. No extra electric field or normal tetrad is introduced. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic StationaryTransform StationaryRotation StationaryRicci ChartCovariance KNConverse ConverseGlue
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_the_same_original_second_projective_Maxwell_field_in_the_actual_mass_normalized_inverse_polar_chart_is_dr_wedge_dt_in_all_sixteen_real_components_while_the_first_true_Maxwell_and_its_dual_vanish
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
    (mass:0<D.sameADMMass) (a β d:ℝ) (a0:0≤a) (dn:0≤d) (unit:d^2+a^2+β^2=1)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d))
    (N:OrbitSpace H.flow H.outside→ℝ):

    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let m:=D.sameADMMass
    let p:=knActualPhysicalOriginalRadialPotential H D
    let k:=knActualRoundParameters m a β d mass a0 unit
    let par:=k.toPhysicalConverse
    let f:=knActualDevelopedLabelsToPhysicalCartesian m (actualRoundLapseScale d) d c R
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d c R o Q σ
    let h:=knActualQToShiftedCartesian par
    let pol:=knActualUnitPolarToNativeQ m
    let back:=raw∘h∘pol
    let A:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
    let B:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧ dist (Q q).val c=actualRoundLapseRadius d (p q) (N q)) →
    ∀K:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen par:Set E),
      (∀q t,K.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (f (Q q).val)) →
      ∀z:knActualNativeQRoom (knExteriorOpenRadial par),
        let y:=knActualNativeQToUnitPolar m z.val
        let J:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel back y
        (A (back y)).1=0 ∧ (A (back y)).2=0 ∧
        (∀u v:E,m⁻¹*(B (back y)).1 (J u) (J v)=axisRead 1 u*axisRead 0 v-axisRead 0 u*axisRead 1 v) ∧
        (fun i j:Ix4=>m⁻¹*(B (back y)).1 (J (eAxis i)) (J (eAxis j)))=actualKNSeedElectricTwo:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro m p k par f raw h pol back A B ss ec ei origin K clock z y J
  let v:=knActualRawPolarSectionPointInDOC H D par d c R o Q σ
  let t:=actualRecoveryOriginalSectionClock H D σ
  let P:=fun x:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D x)).re
  have addr:pol y=z.val:=(kn_actual_true_dimensionless_polar_chart_reaches_each_native_nonpolar_point_with_its_original_jacobian m mass z.val z.property.2).1
  have hZ:h z.val∈knActualShiftedFourCartesianOpen par:=by
    rw [show h z.val=_ from (kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls par 0 0 z).1]
    exact (knActualCartesianWrite par (knActualNativeQProductMap (knExteriorOpenRadial par) z)).property
  have eq:=kn_actual_entire_inverse_cartesian_chart_and_derivative_equal_the_same_original_flow_section_reads H τ D mass a β d a0 dn unit c R o Q σ K clock
  have near:K.invFun=ᶠ[𝓝 (h z.val)] raw:=((knActualShiftedFourCartesianOpen par).isOpen.eventually_mem hZ).mono (fun x hx=>(eq x hx).1)
  have ir:MDifferentiableAt STModel STModel raw (h z.val):=((K.inv_smooth.contMDiffAt ((knActualShiftedFourCartesianOpen par).isOpen.mem_nhds hZ)).mdifferentiableAt (by simp)).congr_of_eventuallyEq near.symm
  have dh:MDifferentiableAt STModel STModel h (pol y):=by
    rw [addr]
    exact mdifferentiableAt_iff_differentiableAt.mpr ((kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole par z.val z.property.2).differentiableAt (by simp))
  have po:MDifferentiableAt STModel STModel pol y:=mdifferentiableAt_iff_differentiableAt.mpr ((kn_actual_dimensionless_polar_chart_and_azimuth_are_smooth_and_have_the_exact_true_tangent m y 0).1.differentiable (by simp) y)
  have bd:MDifferentiableAt NativeSpaceTimeModel STModel back y:=by
    have ir':MDifferentiableAt STModel STModel raw (h (pol y)):=by rwa [addr]
    exact ir'.comp y (dh.comp y po)
  have rr:outer par<axisRead 1 z.val:=z.property.1
  rw [k.actual_converse_has_published_root,(kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin m a β d mass a0 dn unit).1] at rr
  have rd:d<axisRead 1 y-1:=by
    have r:1+d<axisRead 1 z.val/m:=(lt_div_iff₀ mass).mpr (by linarith only [rr,mul_comm (1+d) m,mul_add m 1 d,mul_one m])
    change d<axisRead 1 z.val/m-1
    linarith only [r]
  have ang:axisRead 2 y∈Ioo 0 Real.pi:=by
    change 0<Real.arccos (-axisRead 2 z.val) ∧ Real.arccos (-axisRead 2 z.val)<Real.pi
    exact ⟨Real.arccos_pos.mpr (by linarith only [z.property.2.1]),Real.arccos_lt_pi.mpr (by linarith only [z.property.2.2])⟩
  have polar:=kn_actual_the_true_original_flow_quotient_of_the_raw_inverse_polar_chart_gives_the_radial_lapse_and_developed_germs H D par d mass dn rfl c R o Q σ sec p N origin y rd ang
  have pg:P∘back=ᶠ[𝓝 y](fun y:E=>axisRead 1 y-1):=by
    filter_upwards [polar] with w hw
    have reg:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (v w)
    exact reg.symm.trans hw.1
  have tc:= (kn_actual_the_true_section_clock_on_the_unit_polar_chart_is_adapted_on_all_points_and_its_genuine_differential_is_dt H D par d mass c R o Q σ sec).1
  have tg:t∘back=(fun w:E=>m*axisRead 0 w):=by
    funext w
    have t₀:=congrFun tc w
    change t (back w)/m=axisRead 0 w at t₀
    exact ((div_eq_iff mass.ne').mp t₀).trans (mul_comm _ _)
  have dom:back y∈H.outside:=(v y).property
  have positive:0<((1-knActualRawPhysicalMarkedErnst H D (back y))/2:ℂ).re:=
    (kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la (back y) dom).2.1
  have nz:((1-knActualRawPhysicalMarkedErnst H D (back y))/2:ℂ)≠0:=fun h=>positive.ne' (congrArg Complex.re h)
  have dp:=kn_actual_the_negative_real_second_projective_Ernst_potential_is_genuinely_differentiable_before_using_its_sign_on_every_physical_open_DOC_with_nonzero_Ernst_denominator H D (back y) dom nz
  have dt:= (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss (v y)).mdifferentiableAt (by simp)
  have pj(u:E):knActualOriginalScalarDifferentialRead P (back y) (J u)=axisRead 1 u:=by
    have chain:=mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=RModel) y dp bd u
    have fd:fderiv ℝ (fun w:E=>axisRead 1 w-1) y=axisRead 1:=by
      exact ((axisRead 1).hasFDerivAt.sub_const 1).fderiv
    change mfderiv NativeSpaceTimeModel RModel (P∘back) y u=knActualOriginalScalarDifferentialRead P (back y) (J u) at chain
    rw [mfderiv_eq_fderiv,pg.fderiv_eq,fd] at chain
    exact chain.symm
  have tj(u:E):knActualOriginalScalarDifferentialRead t (back y) (J u)=m*axisRead 0 u:=by
    have chain:=mfderiv_comp_apply (I:=NativeSpaceTimeModel) (I':=STModel) (I'':=RModel) y dt bd u
    have fd:fderiv ℝ (fun w:E=>m*axisRead 0 w) y=m • axisRead 0:=by
      exact (m • axisRead 0:E→L[ℝ]ℝ).hasFDerivAt.fderiv
    change mfderiv NativeSpaceTimeModel RModel (t∘back) y u=knActualOriginalScalarDifferentialRead t (back y) (J u) at chain
    rw [mfderiv_eq_fderiv,tg,fd] at chain
    exact chain.symm
  obtain ⟨fz,iz,wedge,_⟩:=kn_actual_the_one_chosen_zero_Dirac_electric_magnetic_and_second_magnetic_readings_on_each_original_orbit_give_the_two_true_electromagnetic_fields_F1_zero_and_F2_the_negative_clock_wedge_the_radial_potential_throughout_the_entire_DOC_without_a_zero_shift_or_any_independent_tetrad H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero ss ec ei (back y) dom
  have slot(u w:E):m⁻¹*(B (back y)).1 (J u) (J w)=axisRead 1 u*axisRead 0 w-axisRead 0 u*axisRead 1 w:=by
    have wt:=wedge (J u) (J w)
    change (B (back y)).1 (J u) (J w)=knActualOriginalScalarDifferentialRead P (back y) (J u)*knActualOriginalScalarDifferentialRead t (back y) (J w)-knActualOriginalScalarDifferentialRead t (back y) (J u)*knActualOriginalScalarDifferentialRead P (back y) (J w) at wt
    rw [wt,pj u,pj w,tj u,tj w]
    calc
      _=(m⁻¹*m)*(axisRead 1 u*axisRead 0 w-axisRead 0 u*axisRead 1 w):=by ring
      _=_:=by rw [inv_mul_cancel₀ (show m≠0 from mass.ne'),one_mul]
  refine ⟨fz,iz,slot,?_⟩
  funext i j
  rw [slot]
  fin_cases i <;> fin_cases j <;> norm_num [axisRead,eAxis,actualKNSeedElectricTwo]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_second_projective_Maxwell_field_in_the_actual_mass_normalized_inverse_polar_chart_is_dr_wedge_dt_in_all_sixteen_real_components_while_the_first_true_Maxwell_and_its_dual_vanish
