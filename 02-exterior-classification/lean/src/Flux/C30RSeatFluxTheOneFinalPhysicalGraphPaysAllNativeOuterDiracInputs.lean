import _native_ldh_flux_15.C30RSeatFluxOriginalSectionPaysItsNativeRadialMaxwellRateR2
import _native_ldh_flux_15.C30RSeatFluxTheOriginalGaussBookPaysBothNativeUnscaledFullVectorRimsR2
import _native_ldh_flux_15.C30RSeatFluxTheSameMaxwellAndOpticalGradientErrorLivesInEitherNativeHodgeHand

/-! One actual final height, one original Gauss book and the literal ADM
mark supply the metric jet, mass limit, radial integrability price and
full vector remainder together in one and the same native Hodge chart,
before any choice of growing spinor or reflected Maxwell field. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric Matrix MeasureTheory Tod4 RestHarmonic RestNewton
open SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology Manifold ContDiff Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false
variable {P S : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

theorem actual_the_one_final_primitive_and_original_Maxwell_book_pay_all_infinity_prices_for_its_native_growing_spinor
    (H:ClassificationInput (M:=P) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (σ:(OrbitSpace H.flow H.outside)→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (a:(OrbitSpace H.flow H.outside)) (θ:ℝ)
    {t R:(OrbitSpace H.flow H.outside)→ℝ} {E Z:RestActualSpatialDivergenceField C} (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K:(OrbitSpace H.flow H.outside)→M3) (η:(p:P)→TVec p)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    {R₀:ℝ} (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (view:C.chart a=k ∨ C.chart a=knActualReflectedPhysicalOrbitChart k)
    (target:k.target={y|R₀<‖y‖}) (cofinal:D.productRadius≤R₀)
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let u := fun y => (D.a⁻¹)⁻¹ * (D.product.symm (σ (k.symm y))).1 - vInf
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀u:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p u)=0) →
    (∀p,0<N p) → (∀p,(G.S p).n=N p) →
    ContDiffOn ℝ ∞ u {x : SpaceModel | SPre<‖x‖} →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀ y : SpaceModel,RPre<‖y‖ →
      |graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀ i j : Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) y|≤
        APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    ∃ (W:SpaceModel≃L[ℝ]SpaceModel) (eps:Ix3→ℝ),
      (∀i,eps i=1 ∨ eps i= -1) ∧ (∀y i,W y i=eps i*y i) ∧ (∀y,‖W y‖=‖y‖) ∧
      (∀q∈k.source,C.chart a q=W (k q)) ∧
      (∃ R≥1,∃ K≥0,∀y:SpaceModel,R≤‖y‖→y∈(C.chart a).target ∧
        (∀i j,(fun z=>C.metric a z i j)=ᶠ[𝓝 y](fun z=>eps i*eps j*originalSelectedHarmonicMetric C k (W z) i j)) ∧
        |actualNativeElectricCoefficient (C.metric a) (actualPhysicalTransportNativeEPlus E Z a) y y/2-1|
          ≤K*((1+Real.log ‖y‖)/‖y‖)) ∧
      let f:=Filter.comap (fun y:SpaceModel=>‖y‖) atTop
      let L:=trueOuterErnstLapse H τ D
      let h:=C.metric a
      let U:=L ∘ W
      (Tendsto (fun y i j=>nativeSpinConformalMetric h U y i j) f (𝓝 actualSpinIdentitySlots) ∧
        ∃ B≥0,∀ᶠ y in f,(U y)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric h U) y
          ≤B*Real.exp (-(1/3:ℝ)*Real.log ‖y‖)) ∧
      (∀ s:ℝ,|s|≤1→Tendsto (fun y=>U y • (actualSpinCoframe (h y) *ᵥ
        (E.vector a y-(s/2) • Z.vector a y).ofLp)-actualNativeFrameD h U y) f (𝓝 0)) ∧
      Tendsto (fun y=>U y/‖y‖) f (𝓝 D.sameADMMass⁻¹) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N u kc ki ss ce ci hs hp unit orth np nslot us uj src
  obtain ⟨W,eps,hand,coords,iso,read,rim⟩ :=
    actual_the_one_original_final_harmonic_height_and_Gauss_book_produce_the_native_radial_Maxwell_price_in_either_Hodge_hand
      H D mp σ sec C a θ G K η book k view target cofinal cut vInf SPre RPre APre Ap nPre
      kc ki ss ce ci hs hp unit orth np nslot us uj src
  let f:=Filter.comap (fun y:SpaceModel=>‖y‖) atTop
  let L:=trueOuterErnstLapse H τ D
  let γ:=fun y=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
  let g:=originalSelectedHarmonicMetric C k
  let q:=fun y=>k.symm y
  let Q:=fun y=>(originalSelectedHarmonicTriad C k y).transpose
  have sub:k.source⊆(C.chart a).source:=by
    rcases view with same|reverse
    · rw [same]
    · rw [reverse]
      exact fun x hx=>⟨hx,mem_univ _⟩
  have far:Tendsto (fun y:SpaceModel=>‖y‖) f atTop:=tendsto_comap
  have farW:Tendsto (fun y:SpaceModel=>‖W y‖) f atTop:=by simpa only [iso] using far
  have into:Tendsto (fun y:SpaceModel=>W y) f f:=
    tendsto_comap_iff.mpr farW
  have mark:=the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D k cofinal target cut kc ki
  have ls := the_same_original_ADM_mark_and_Gauss_chambers_give_smooth_positive_optical_height_on_the_entire_actual_tail
    H D σ sec C θ G.S K G.fE G.X G.db G.b book mark cofinal ce
  have ld (y:SpaceModel) (hy:y∈k.target):DifferentiableAt ℝ L y:=
    ((ls.1 y hy).contDiffAt (k.open_target.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨r,rr,B,Bp,out⟩:=rim
  have same:∀ᶠ y in f,∀i j,
      (fun z=>C.metric a z i j)=ᶠ[𝓝 y](fun z=>eps i*eps j*g (W z) i j):=
    (far.eventually_ge_atTop r).mono (fun y h=>(out y h).2.1)
  obtain ⟨_,_,hjet⟩:=
    the_same_final_height_and_its_true_flat_source_pay_the_marked_ADM_conformal_metric_and_first_jet_before_choosing_any_spinor
      H D mp σ sec C θ G.S K G.fE G.X G.db G.b η book R₀ k target cofinal cut
      vInf SPre RPre APre Ap nPre kc ki ss ce ci hs hp unit orth np nslot us uj src
  obtain ⟨weak,jet⟩:=hjet (fun y:SpaceModel=>W y) farW
  obtain ⟨flat,J,Jp,price⟩:=jet (fun y=>Real.log ‖y‖) (Eventually.of_forall (fun y=>by rw [iso]))
  have geom:∀ᶠy in f,W y∈k.target :=(farW.eventually_gt_atTop R₀).mono (fun y h=>by rw [target];exact h)
  have gd:∀ᶠy in f,∀i j,DifferentiableAt ℝ (fun z=>nativeSpinConformalMetric g L z i j) (W y):=by
    filter_upwards [weak,geom] with y t hy
    have dif:=ld _ hy
    have rY:D.productRadius<‖W y‖:=cofinal.trans_lt (by simpa only [target,mem_setOf_eq] using hy)
    intro i j
    have γd: DifferentiableAt ℝ (fun z=>γ z i j) (W y):=
      (literal_spatial_optical_metric_is_smooth_at_every_original_ADM_point H τ D _ rY i j).differentiableAt (by simp)
    exact (γd.sub (((dif.pow 2).mul (t.2.1 i)).mul (t.2.1 j))).congr_of_eventuallyEq (t.1 i j)
  have jetN:=actual_native_ADM_sign_leaves_both_the_true_conformal_limit_and_weighted_seed_price_unchanged
    id (fun y=>Real.log ‖y‖) W eps hand coords g (C.metric a) L J same gd flat price
  refine ⟨W,eps,hand,coords,iso,read,⟨r,rr,B,Bp,out⟩,
    ⟨jetN.1,J,Jp,jetN.2⟩,?_,?_⟩
  · obtain ⟨_,Rv,_,Bv,_,vjet⟩ :=
      the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
        H D mp σ sec mark cut vInf SPre RPre APre Ap nPre ss us uj src
    let Rold:=max D.cutRadius D.productRadius
    let Rmax:=max R₀ (max Rold Rv)
    have graph:∀ᶠy in f,ActualGraphOnMeasuredOpticalMetric (γ y) (g y) (L y) (G.S (q y)).n
        (Q y *ᵥ G.X (q y)) Bv ‖D.sameADMMass⁻¹ • y‖ := by
      filter_upwards [far.eventually_gt_atTop Rmax] with y hy
      have yk:y∈k.target := by rw [target]; exact (le_max_left _ _).trans_lt hy
      have yr:Rold<‖y‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hy
      have yz:Rv<‖y‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hy
      have hq := (C.chart (q y)).map_source (C.memSource (q y))
      exact (the_original_ADM_mark_and_same_final_section_give_the_exact_optical_rank_one_identity_before_any_slope_bound
        H D σ sec C θ mark cut Rold (le_max_left _ _) (le_max_right _ _) y yk yr
        (G.S (q y)) (K (q y)) (G.fE (q y)) (G.X (q y)) (G.db (q y)) (G.b (q y)) Bv η (book (q y))
        ss (ce (q y)) (ci (q y)) unit orth np (nslot (q y)) (hs _ _ hq) (hp _ _ hq) (ls.2 y yk)).2 (vjet y yz).2.2.2
    have threshold:∀ᶠy in f,t (q y)<1 := Eventually.of_forall fun y=>by
      rw [G.threshold (q y)]
      exact (SwitchedFlux.actual_physical_slot_threshold_below_one (G.S (q y))).2.trans_lt (by norm_num)
    intro s sh
    have raw:=actual_the_same_final_original_Gauss_book_and_real_harmonic_mark_pay_both_full_unscaled_Maxwell_vector_remainders_before_any_growing_spinor
      H D mp mark σ sec C θ G K book a W sub read Bv ce ci hs hp threshold graph s sh
    exact actual_the_entire_original_Maxwell_error_transports_to_the_native_Hodge_chart_with_no_new_vector_estimate
      G k a W eps hand coords sub read hs hp L s id f (geom.mono (fun y hy=>⟨hy,ld _ hy⟩)) (raw.comp into)
  · simpa only [Function.comp_apply,iso] using original_measured_lapse_calibration H τ D mp
      (fun y:SpaceModel=>W y) farW
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.actual_the_one_final_primitive_and_original_Maxwell_book_pay_all_infinity_prices_for_its_native_growing_spinor
