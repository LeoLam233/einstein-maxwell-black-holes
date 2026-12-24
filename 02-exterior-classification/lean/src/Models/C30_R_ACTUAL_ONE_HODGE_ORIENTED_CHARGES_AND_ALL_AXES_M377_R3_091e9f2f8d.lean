import TOD2_C30R_ACTUAL_THE_PHYSICAL_MASS_CALIBRATED_GLOBAL_ORBIT_CHART_AND_SIGNED_ADM_FLUXES_PRODUCE_THE_TRUE_FOUR_DIMENSIONAL_KERR_NEWMAN_EXTERIOR_CLOCK_GENERATOR_HORIZON_RADIUS_AND_BOTH_SIGNED_CHARGES_M340
import TOD2_C30R_ACTUAL_THE_RAW_DYONIC_FIELDS_AND_ALL_TEN_METRIC_SLOTS_ON_THE_ORIGINAL_UNSCALED_KILLING_POLAR_CHART_IDENTIFY_THE_ACTUAL_GLOBAL_KERR_NEWMAN_EXTERIOR_INCLUDING_ITS_AXES_AND_ALL_TRUE_INNER_ENDS_M361_R6
import TOD2_C30R_ACTUAL_ALL_ORIGINAL_LORENTZ_AND_DYONIC_FARADAY_SLOTS_IN_THE_REAL_FOUR_DIMENSIONAL_BACK_CHART_FROM_THE_SAME_SINGLE_SIGNED_ROUND_DEVELOPMENT_AND_THE_TWO_HODGE_ORIENTED_RAW_GAUSS_SECTIONS_M376_R3

/-! A genuine developed non-MP shell, including its single angular orientation and its native metric registration, suffices for the published original exterior. The final four-chart, both Maxwell parts, horizon root and charges are produced, rather than prescribed. -/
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
private def KnActualOriginalOneDevelopedRoundBranchGivesItsPublishedExterior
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

    (p₀:NNReal) (p1:p₀<1) (lip:LipschitzWith p₀ (normOriginalRestHarmonicSpatialDisplacement D.u))
    (speed d ε:ℝ) (vel:0≤speed) (dn:0≤d) (hand:ε=1 ∨ ε= -1)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (fr:(actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε)
    (o:OrbitSpace H.flow H.outside)
    (P:OrbitSpace H.flow H.outside≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (N:OrbitSpace H.flow H.outside→ℝ) : Prop :=
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let m:=D.sameADMMass
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation sA
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation sA
    let charge:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(m:ℂ)
    let β:=Real.sqrt (Complex.normSq charge)
    let a:=m*speed
    let p:=knActualPhysicalOriginalRadialPotential H D
    let b:=fun q=>(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).im
    let l:=m*actualRoundLapseScale d
    let κ:=fun q=>(σ q).val
    let g:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let T:=fun w:M=>D.a⁻¹ • H.T w
    let u:=fun q=>Real.log (p q+N q)
    let Xg:=knActualDevelopedOriginalSpatialShift (κ∘e.symm) g T (u∘e.symm)

    (∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2) →
    (∀q,(P q).1.val=u q-Real.log (actualRoundLapseScale d) ∧
      (P q).2.val=Real.exp (-(P q).1.val) • (l⁻¹ • (e q-c))) →
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀t∈e.target,restMassActualNativeSectionPointSign H D.orientation (κ∘e.symm) t=ε) →
    Complex.mk (Real.cos θ) (Real.sin θ)=restActualChargeNormalizingPhase charge →
    m^2*speed^2=1-β^2-d^2 →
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


      ∃k:KNParameters, k.mass=m ∧ k.angularMomentum=m^3*speed ∧ k.outerRadius=m+m*d ∧ (k.degenerate↔d=0) ∧
        k.electric*Real.cos θ=Qe ∧ k.electric*Real.sin θ=Qm ∧
        MatchesElectricKNAt H k D.a⁻¹ θ ∧ ExteriorClassificationConclusion H

theorem kn_actual_a_single_logarithmic_development_at_the_measured_original_mass_and_the_real_signed_Killing_axis_force_the_public_global_Kerr_Newman_classification_without_specifying_any_four_dimensional_chart_any_Kerr_fields_or_any_charge_phase_at_the_axes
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

    (p₀:NNReal) (p1:p₀<1) (lip:LipschitzWith p₀ (normOriginalRestHarmonicSpatialDisplacement D.u))
    (speed d ε:ℝ) (vel:0≤speed) (dn:0≤d) (hand:ε=1 ∨ ε= -1)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (fr:(actualSpatialTransferMatrix R.toContinuousLinearEquiv.toContinuousLinearMap).det=ε)
    (o:OrbitSpace H.flow H.outside)
    (P:OrbitSpace H.flow H.outside≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (N:OrbitSpace H.flow H.outside→ℝ) :
    KnActualOriginalOneDevelopedRoundBranchGivesItsPublishedExterior H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero mp sA sc sp p₀ p1 lip speed d ε vel dn hand c R fr o P e full N := by
  unfold KnActualOriginalOneDevelopedRoundBranchGivesItsPublishedExterior
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro m far Qe Qm charge β a p b l κ g T u Xg src polar ss ef ei ec ic pos phase balance metric cost gram spin
  have kk:0<actualRoundLapseScale d:=actual_round_lapse_scale_positive d
  have lp:0<l:=mul_pos mp kk
  let L:=actualRecoveryRoundPolarHomeomorph (0:SpaceModel) (actualRoundInnerRadius d) (actual_round_inner_radius_cases d dn).2.2
  let Q:=P.trans L.symm
  let Z:=fun q=>(l⁻¹:ℝ) • (e q-c)
  have label(q): (Q q).val=Z q:=by
    change (0:SpaceModel)+Real.exp (P q).1.val • (P q).2.val=Z q
    rw [(polar q).2,zero_add,smul_smul,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]
  have marked(q):e q=c+l • (Q q).val:=by
    rw [label]
    change e q=c+l • l⁻¹ • (e q-c)
    rw [smul_smul,mul_inv_cancel₀ lp.ne',one_smul,add_sub_cancel]
  have rad(q):dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q):=by
    change dist (0+Real.exp (P q).1.val • (P q).2.val) 0=_
    have nrm:‖(P q).2.val‖=1:=by simpa [GraphUnitSphere,Metric.mem_sphere,dist_eq_norm] using (P q).2.property
    rw [zero_add,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),nrm,mul_one,(polar q).1,Real.exp_sub,Real.exp_log kk]
    change Real.exp (Real.log (p q+N q))/actualRoundLapseScale d=_
    rw [Real.exp_log (add_pos (src q).1 (src q).2.1)]
    rfl
  have paid(q):0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧ dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q):=
    ⟨(src q).1,(src q).2.1,(src q).2.2,rad q⟩
  obtain ⟨unit,mass,_spin,am,root,extremal,el,ma,time,K,flow,gen,_⟩:=
    kn_actual_the_single_developed_physical_shell_after_its_mass_is_identified_with_the_measured_original_ADM_mass_produces_the_actual_four_dimensional_exterior_chart_both_signed_charges_the_horizon_gap_and_its_one_stationary_generator H τ D p₀ p1 lip mp sA Qe Qm θ d speed vel dn rfl rfl e full c R.symm P σ sec phase balance (fun q=>(polar q).2) ef ei ss
  let k:=knActualRoundParameters m a β d mp (mul_nonneg mp.le vel) unit
  let labelKN:=knActualDevelopedLabelsToPhysicalCartesian m (actualRoundLapseScale d) d 0 R.symm
  have flow'(q)(t):K.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (labelKN (Q q).val):=by rw [label];exact flow q t
  have fields:=kn_actual_the_genuine_raw_nonpolar_chart_of_the_single_round_development_and_the_original_ADM_magnetic_axis_recover_all_ten_original_metric_slots_and_both_real_unphased_Maxwell_tensors_on_every_polar_velocity_pair H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero mp sA sc sp a d ε (mul_nonneg mp.le vel) dn hand c R fr o Q e full N paid marked ss ei ec ic pos phase metric cost gram spin unit K flow'
  obtain ⟨genuine,concl⟩:=kn_actual_a_physical_Kerr_backchart_with_the_actual_old_metric_and_both_unrotated_Faraday_rows_on_its_nonpolar_set_gives_the_published_global_exterior_with_its_genuine_original_horizon_and_same_two_signed_charges H D mp a d θ (mul_nonneg mp.le vel) dn Qe Qm 0 R.symm o Q σ time phase unit K flow' gen fields
  exact ⟨k,mass,am,root,extremal,el,ma,genuine,concl⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_logarithmic_development_at_the_measured_original_mass_and_the_real_signed_Killing_axis_force_the_public_global_Kerr_Newman_classification_without_specifying_any_four_dimensional_chart_any_Kerr_fields_or_any_charge_phase_at_the_axes
