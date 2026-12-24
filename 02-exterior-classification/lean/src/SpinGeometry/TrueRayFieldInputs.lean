import _native_ldh_flux_15.C30RSeatFluxOpticalRim
import C30RSeatSpin.OriginalADMGrowth

/-! Specialize the proved physical-input construction to output all local
arrays for the signed radial Maxwell price. Neither a seed, boundary
test, or comparison amplitude occurs among its premises. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux C30RSeatFlux RestNewton StationaryRicci SpinEnd EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
variable {M Surf:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Surf] [ChartedSpace SpaceModel Surf] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ Surf]
theorem native_original_ADM_gives_all_signed_local_arrays_without_any_test_amplitude
    (H:ClassificationInput (M:=M) (S:=Surf)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1)
    {V:Type*}{f:Filter V}(y:V→SpaceModel)(g:SpatialCov2)(TV ZV:V→SpaceModel→Tangent)
    (S:V→ActualPairSlot)(e X:V→V3)(ell:SpaceModel→ℝ)(A:ℝ)
    (far:Tendsto (fun j=>‖y j‖) f atTop)
    (geom:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧
      (∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (y j)) x) ∧
      0<ell (y j) ∧ DifferentiableAt ℝ ell (y j))
    (conf:Tendsto (fun j=>(ell (y j))^2 • g (y j)) f (𝓝 1))
    :
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let Φ:=fun p=>phase*C.complexPotential (restTimeWrittenSlice τ p)
    (∀ᶠj in f,PhysicalSignedOriginalRimRegistration
      g (TV j) (ZV j) Er Φ ell (S j) (e j) (X j) (y j) A μ) →
    ∃β:ℂ,∃B≥2,∀ᶠj in f,PhysicalPotGradOriginalRows g (TV j) (ZV j) Er Φ β ell (S j) (e j) (X j) (y j) B μ := by
  intro μ C ψ Er Φ raw
  let β:=phase*((O.critical.coefficient (.inr false):ℂ)+Complex.I*(O.critical.coefficient (.inr true):ℂ))/(μ:ℂ)
  let lsrc:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq ((1-Er z)/2))
  have id:∀ᶠj in f,actualWeakErnstU Er (y j)≠0 ∧ ell (y j)=lsrc (y j):=by
    filter_upwards [geom,raw] with j g0 j0
    exact physical_positive_original_square_recovers_the_Killing_lapse C ψ τ phase unit (y j) _ g0.2.2.1 j0.square.eq_of_nhds
  let r₀:=max O.cutRadius 0+1
  have rr:O.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rpos:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  have corr:= original_measured_lapse_calibration H τ O mp y far
  have ratio:Tendsto (fun j=>ell (y j)/‖y j‖) f (𝓝 μ⁻¹):=by
    apply corr.congr'
    filter_upwards [id] with j hj
    change lsrc (y j)/‖y j‖ = ell (y j)/‖y j‖
    rw [hj.2]
  have cal:=positive_mass_conformal_limit_gives_the_full_original_metric_window
    (fun j=>‖y j‖) (fun j=>ell (y j)) (fun j=>g (y j)) μ mp far ratio conf
  obtain ⟨R₂,_,K,_,prices⟩:=actual_spin_the_original_positive_mass_and_any_unit_duality_phase_supply_the_four_true_reciprocal_and_ratio_Log_prices_on_every_native_cartesian_ray_jointly H τ O mp phase unit
  obtain ⟨R₃,_,_,_,diff⟩:=rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ O
  let B:=max 2 (max K A)
  have two:2≤B:=le_max_left _ _
  have kB:K≤B:=(le_max_left _ _).trans (le_max_right _ _)
  have aB:A≤B:=(le_max_right _ _).trans (le_max_right _ _)
  have scaled:Tendsto (fun j=>‖μ⁻¹ • y j‖) f atTop:=by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [far.eventually_ge_atTop (t*μ)] with j h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),inv_mul_eq_div,le_div_iff₀ mp];exact h
  have all:∀ᶠj in f,PhysicalPotGradOriginalRows g (TV j) (ZV j) Er Φ β ell (S j) (e j) (X j) (y j) B μ:=by
    filter_upwards [raw,geom,id,cal,scaled.eventually_gt_atTop R₂,far.eventually_gt_atTop R₃] with j j0 g0 i0 hcal sfar ofar
    obtain ⟨ed,fd,_⟩:=diff (y j) ofar
    apply physical_original_rim_uses_its_own_ADM_estimates _ _ _ _ _ β _ _ _ _ _ A B K μ kB aB two j0 g0.1 g0.2.1
    · have eqnorm : ‖μ⁻¹ • y j‖=‖y j‖/μ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (show 0<μ from mp)),inv_mul_eq_div]
      simpa only [eqnorm] using hcal
    · exact prices _ sfar
    · exact g0.2.2.2
    · exact ed
    · exact fd.const_mul phase
    · exact i0.1
  exact ⟨β,B,two,all⟩

theorem the_original_graph_and_its_measured_fields_give_the_full_true_spherical_radial_data_without_any_test_amplitudes
    (H:ClassificationInput (M:=M) (S:=Surf)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass)(phase:ℂ)(unit:Complex.normSq phase=1)
    {V:Type*}{f:Filter V}(y:V→SpaceModel)(g:SpatialCov2)
    (S:V→ActualPairSlot)(e X:V→V3)(A:ℝ)
    (far:Tendsto (fun j=>‖y j‖) f atTop)
    (geom:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧ (∀x:Tangent,x≠0→0<spinPhysicalQuadratic (g (y j)) x))
    :
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let Φ:=fun p=>phase*C.complexPotential (restTimeWrittenSlice τ p)
    let L:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU Er z))
    let γ:=fun z=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ z)
    (∀ᶠj in f,OriginalOpticalScalarRimAt γ g Er Φ L (S j) (e j) (X j) (y j) A μ) →
    ∃TV ZV:V→SpaceModel→Tangent,∃β:ℂ,∃B≥2,∀ᶠj in f,PhysicalPotGradOriginalRows g (TV j) (ZV j) Er Φ β L (S j) (e j) (X j) (y j) B μ := by
  intro μ C ψ Er Φ L γ raw
  let r₀:=max O.cutRadius 0+1
  have rr:O.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rp:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  have ratio:Tendsto (fun j=>L (y j)/‖y j‖) f (𝓝 μ⁻¹):=
    original_measured_lapse_calibration H τ O mp y far
  have Lpos:∀ᶠj in f,0<L (y j):=by
    filter_upwards [ratio.eventually_const_lt (show 0<μ⁻¹ from inv_pos.mpr mp),far.eventually_gt_atTop 0] with j price pos
    simpa only [zero_mul] using (lt_div_iff₀ pos).mp price
  let r:=fun j=>‖μ⁻¹ • y j‖
  have sreq(j):r j=‖y j‖/μ:=by
    change ‖μ⁻¹ • y j‖=‖y j‖/μ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (show 0<μ from mp)),inv_mul_eq_div]
  have sr:Tendsto r f atTop:=by
    apply tendsto_atTop.mpr;intro z
    exact (far.eventually_ge_atTop (z*μ)).mono (fun j pj=>by rw [sreq];exact (le_div_iff₀ mp).mpr pj)
  have rat:Tendsto (fun j=>L (y j)/r j) f (𝓝 1):=by
    have s:=ratio.mul_const μ
    rw [inv_mul_cancel₀ (show μ≠0 from mp.ne')] at s
    exact s.congr (fun j=>by rw [sreq];simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv];ring)
  have opt:=original_critical_ADM_optical_metric_converges_on_every_escaping_filter O.critical O.cutDomain y far
  obtain ⟨conf,weak⟩:=native_weak_graph_on_the_same_optical_metric_has_the_true_induced_metric_limit (fun j=>γ (y j)) (fun j=>g (y j)) r (fun j=>L (y j)) (fun j=>(S j).n) X A sr rat opt (raw.mono (fun _ k=>k.graph))
  obtain ⟨T,_,_,_,diff⟩:=rest_mass_the_single_original_H_and_its_true_unscaled_ADM_receipt_alone_produce_all_complex_Ernst_and_native_Maxwell_critical_first_rows_jointly_on_the_entire_physical_tail H τ O
  have dd(j:V)(hl:0<L (y j))(hi:T<‖y j‖):=
    (original_physical_lapse_supplies_its_corrected_scalar_square_germ_and_own_derivative C ψ τ phase unit (y j) hl (diff _ hi).1 ((diff _ hi).2.1.const_mul phase)).2
  have gg:∀ᶠj in f,(∀a b,g (y j) a b=g (y j) b a) ∧
      (∀t:Tangent,t≠0→0<spinPhysicalQuadratic (g (y j)) t) ∧ 0<L (y j) ∧ DifferentiableAt ℝ L (y j):=by
    filter_upwards [geom,Lpos,far.eventually_gt_atTop T] with j gj pp hj
    exact ⟨gj.1,gj.2,pp,(dd j pp hj).1⟩
  let TV:=fun (j:V) (_:SpaceModel)=>(actualSpinFrame (g (y j))).mulVec (EStar (S j) (e j) (-(actualWeakErnstP Er (y j)).im))
  let ZV:=fun (j:V) (_:SpaceModel)=>(actualSpinFrame (g (y j))).mulVec (cross3 (X j) (S j).c)
  refine ⟨TV,ZV,?_⟩
  apply native_original_ADM_gives_all_signed_local_arrays_without_any_test_amplitude H τ O mp phase unit y g TV ZV S e X L A far gg conf
  filter_upwards [raw,weak,geom,Lpos,far.eventually_gt_atTop T] with j g0 wr gj pp hj
  exact ⟨wr,g0.re,g0.first,g0.second,(dd j pp hj).2,
    actual_optical_graph_itself_pays_the_Killing_clock_relation _ _ _ _ _ _ _ pp gj.1 gj.2 g0.graph,g0.rows,rfl,rfl⟩


#print axioms the_original_graph_and_its_measured_fields_give_the_full_true_spherical_radial_data_without_any_test_amplitudes
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin