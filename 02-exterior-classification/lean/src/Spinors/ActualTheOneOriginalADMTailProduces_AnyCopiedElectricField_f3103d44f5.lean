import integration_tod3.SpinActualAllTruePolarRaysAndTheirPositiveGreenAnnulusAreProvidedByTheOriginalPhysicalCartesianEndAtItsCorrectUnscaledADMMass
import integration_tod3.SpinActualAnInvolutivePhysicalIsometryTransportsOnlyTheOriginalSpatialObserverWithNoChoiceOfChart
import integration_tod3.SpinActualTheNativeElectricRayPairingOnlyNeedsTheTrueIsometricPushOfTheOriginalObserverVector

/-!
One late round ADM chart on the original open half of the actual
double supplies both the annihilator and the growing-anchor rays.
The cylindrical volume constant comes from the original mass and
the electric coefficient uses the original E★−Z/2, not a smooth
Maxwell extension onto the copied half.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_original_ADM_radius_and_its_signed_Maxwell_estimate_construct_the_same_true_positive_rays_needed_for_both_Dirac_density_and_its_unscaled_growing_anchor
    (D : ActualSpinEndHeightCover M I)
    (sm : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (i : I) (iU : D.tail i⊆U) (Λ : M→ℝ) (μ : ℝ) (mp : 0<μ)
    (sy : ∀y∈(A.chart p).target,∀j k,A.metric p y j k=A.metric p y k j)
    (po : ∀y∈(A.chart p).target,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (R K : ℝ) (K₀ : 0≤K)
    (outer : ∀y : SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧
      (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (lc : ∀y : ℝ→SpaceModel,(∀ᶠr in atTop,‖y r‖=r)→
      Tendsto (fun r=>Λ ((A.chart p).symm (y r))/r) atTop (𝓝 μ⁻¹))
    (metric : Tendsto (fun x j k=>nativeSpinConformalMetric (A.metric p)
      (Λ ∘ (A.chart p).symm) (A.chart p x) j k) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (price : ∀y : SpaceModel,R≤‖y‖→
      |actualNativeElectricCoefficient (A.metric p)
        (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z p) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖)) :
    let obs := actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl M) U Uo E Z
    ∃ C : ActualMarkedOneSidedRays (A:=A) D U obs GraphUnitSphere actualSpinAngularMeasure,
      C.map=actualMarkedPolarRayMap A p ∧ R≤Real.exp C.s₀ ∧
      (∀y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget U p ∧
        D.height ((A.chart p).symm y)=Real.log ‖y‖ ∧ (∀j k,|(‖y‖^2 • A.metric p y) j k|≤μ^2+1)) ∧
      (∀a,∀ᶠr in atTop,C.map (a,r)∈D.tail i ∧ D.depth i (C.map (a,r))=r) ∧
      (∀a,Tendsto (fun r=>(μ*Λ (C.map (a,r)))*Real.exp (-r)) atTop (𝓝 1)) ∧
      (∀a r,C.s₀≤r→let y:=actualSpinPolarLog (a,r);
        actualNativeElectricCoefficient (A.metric p) (obs p) y y=2*C.electric a r) ∧
      (∀a,IntegrableOn (fun r=>C.electric a r-1) (Ici C.s₀)) ∧
      ∀a,(∫ r in Ici C.s₀,|C.electric a r-1|)≤4*K*Real.exp (-C.s₀/2) := by
  classical
  intro obs
  have scaled := actual_spin_the_true_raw_conformal_metric_and_reciprocal_old_ADM_lapse_give_the_unscaled_squared_mass_in_every_direction
    D p i R μ mp Λ outer lc metric
  obtain ⟨_,R₁,mb⟩ := actual_spin_the_old_H_cartesian_metric_keeps_its_cube_of_mass_volume_density_and_its_finite_true_radial_speed_bound
    (A.metric p) μ mp scaled
  obtain ⟨s,sp,sr,sk⟩ := actual_outer_choose_one_log_radius_for_both_fixed_prices (max R (max R₁ (Real.exp 2))) K K₀
  have sr₀ : R≤Real.exp s := (le_max_left _ _).trans sr.le
  have sr₁ : R₁≤Real.exp s := (le_max_left _ _).trans ((le_max_right _ _).trans sr.le)
  have s₂ : 2≤s := Real.exp_le_exp.mp ((le_max_right _ _).trans ((le_max_right _ _).trans sr.le))
  have cap (y : SpaceModel) (hy : Real.exp s≤‖y‖) : y∈A.halfWrittenTarget U p ∧
      D.height ((A.chart p).symm y)=Real.log ‖y‖ ∧ ∀j k,|(‖y‖^2 • A.metric p y) j k|≤μ^2+1 := by
    have d := outer y (sr₀.trans hy)
    have l : s≤Real.log ‖y‖ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos s) hy
    refine ⟨⟨d.1,iU d.2.1⟩,?_,(mb y (sr₁.trans hy)).2⟩
    rw [D.height_on_end i d.2.1,d.2.2,actual_spin_depth_profile_far _ (s₂.trans l)]
  have rad (a : GraphUnitSphere) (r : ℝ) (hr : s≤r) : Real.exp s≤‖actualSpinPolarLog (a,r)‖ := by
    rw [actual_spinPolarLog_radius]
    exact Real.exp_le_exp.mpr hr
  have ray (a : GraphUnitSphere) (r : ℝ) (hr : s≤r) :
      actualMarkedPolarRayMap A p (a,r)=(A.chart p).symm (actualSpinPolarLog (a,r)) := by
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ (cap _ (rad a r hr)).1.1
  have depth (a : GraphUnitSphere) (r : ℝ) (hr : s≤r) :
      actualMarkedPolarRayMap A p (a,r)∈D.tail i ∧
        D.depth i (actualMarkedPolarRayMap A p (a,r))=r ∧
        D.height (actualMarkedPolarRayMap A p (a,r))=r := by
    rw [ray a r hr]
    have O := outer _ (sr₀.trans (rad a r hr))
    refine ⟨O.2.1,?_,?_⟩
    · rw [O.2.2,actual_spinPolarLog_radius,Real.log_exp]
    · rw [(cap _ (rad a r hr)).2.1,actual_spinPolarLog_radius,Real.log_exp]
  have Id : ActualNativeSpatialIsometry A (Homeomorph.refl M) :=
    actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A sm
  have ec (j : Ix3) : ContinuousOn (fun y=>obs p y j) (A.halfWrittenTarget U p) :=
    actual_original_native_EPlus_has_continuous_slots_on_the_one_chosen_open_half A (Homeomorph.refl M)
      Id (fun _=>rfl) U Uo E Z p j sy po
  have result := actual_spin_the_real_original_growing_rays_have_their_exact_physical_electric_read_and_true_volume_constant_at_every_positive_mass_scale
    D U obs p s ec (fun y h=>(cap y h).1) (2/μ^3) (by positivity) (fun y h=>(mb y (sr₁.trans h)).1)
    (fun a r h=>(depth a r h).2.2) sy po K K₀ sp sk (fun y h=>price y (sr₀.trans h))
  let C := Classical.choose result
  have Cdata := Classical.choose_spec result
  have Cs := Cdata.1
  have Cm := Cdata.2.1
  have Ce := Cdata.2.2.1
  have Ci := Cdata.2.2.2
  refine ⟨C,Cm, Cs ▸ sr₀, Cs ▸ cap, ?_, ?_, (fun a r h=>Ce a r (Cs ▸ h)),
    (fun a=>(Ci a).1), (fun a=>(Ci a).2.trans_eq (congrArg (fun u : ℝ=>4*K*Real.exp (-u/2)) Cs.symm))⟩
  · intro a
    rw [Cm]
    exact (eventually_ge_atTop s).mono (fun r h=>⟨(depth a r h).1,(depth a r h).2.1⟩)
  · intro a
    rw [Cm]
    let Q := fun y : SpaceModel=>μ*Λ ((A.chart p).symm y)
    have lq (y : ℝ→SpaceModel) (yr : ∀ᶠ r in atTop,‖y r‖=r) :
        Tendsto (fun r=>Q (y r)/r) atTop (𝓝 1) := by
      simpa only [Q,mul_div_assoc,mul_inv_cancel₀ mp.ne'] using (lc y yr).const_mul μ
    have fd : Tendsto (fun r=>‖actualSpinPolarLog (a,r)‖) atTop atTop := by
      simpa only [actual_spinPolarLog_radius] using Real.tendsto_exp_atTop
    apply (actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres
      Q 1 lq (fun r=>actualSpinPolarLog (a,r)) fd).congr'
    filter_upwards [eventually_ge_atTop s] with r h
    rw [ray a r h,actual_spinPolarLog_radius,Real.exp_neg, div_eq_mul_inv]

#print axioms ActualSpinEndHeightCover.actual_one_original_ADM_radius_and_its_signed_Maxwell_estimate_construct_the_same_true_positive_rays_needed_for_both_Dirac_density_and_its_unscaled_growing_anchor
end
end EMClassification.Tod3.SpinEnd
