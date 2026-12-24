import _native_ldh_flux_15.C30RSeatFluxActualGraphAndOneCorrectedSeedPayTheWholeOutgoingRimR4
import _native_ldh_flux_15.C30RSeatFluxTrueNativeRadialCoefficientIsOriginalSignedCartesianRayR3
import _native_ldh_flux_15.C30RSeatFluxNativeSpinObserverSamePhysicalJetInEitherHodgeHand

/-! Starting with one actual physical Gauss book and the true final
harmonic height, pay the uniform original spin radial coefficient in
the very chart used by the native spinor. No independent signed
coefficient, rotated Faraday, or conformal radius is an assumption. -/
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

theorem actual_the_one_original_final_harmonic_height_and_Gauss_book_produce_the_native_radial_Maxwell_price_in_either_Hodge_hand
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
      ∃ R≥1,∃ K≥0,∀y:SpaceModel,R≤‖y‖→y∈(C.chart a).target ∧
        (∀i j,(fun z=>C.metric a z i j)=ᶠ[𝓝 y](fun z=>eps i*eps j*originalSelectedHarmonicMetric C k (W z) i j)) ∧
        |actualNativeElectricCoefficient (C.metric a) (actualPhysicalTransportNativeEPlus E Z a) y y/2-1|
          ≤K*((1+Real.log ‖y‖)/‖y‖) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro κ met N u kc ki ss ce ci hs hp unit orth np nslot us uj src
  obtain ⟨W,eps,hand,coords,iso,sub,read,metric⟩ :=
    actual_own_ADM_spin_observer_in_either_hodge_hand_uses_the_same_physical_gram_from_the_literal_harmonic_chart_by_one_radius_preserving_sign
      G k a view hs hp
  have mark:=the_original_saved_harmonic_cut_registers_both_complex_potentials_in_that_very_same_chart H D k cofinal target cut kc ki
  let L:=trueOuterErnstLapse H τ D
  let γ:=fun y=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
  let g:=originalSelectedHarmonicMetric C k
  let q:=fun y=>k.symm y
  let Q:=fun y=>(originalSelectedHarmonicTriad C k y).transpose
  obtain ⟨_,Rv,_,Bv,_,vjet⟩ :=
    the_actual_final_maximal_heights_own_Newton_profile_pays_its_real_optical_covector_in_both_ADM_radius_units
      H D mp σ sec mark cut vInf SPre RPre APre Ap nPre ss us uj src
  let f:=Filter.comap (fun y:SpaceModel=>‖y‖) atTop
  have far:Tendsto (fun y:SpaceModel=>‖y‖) f atTop:=tendsto_comap
  let Rold:=max D.cutRadius D.productRadius
  let Rmax:=max R₀ (max Rold Rv)
  have lp : ∀ y∈k.target,0<L y :=
    (the_same_original_ADM_mark_and_Gauss_chambers_give_smooth_positive_optical_height_on_the_entire_actual_tail
      H D σ sec C θ G.S K G.fE G.X G.db G.b book mark cofinal ce).2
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
      ss (ce (q y)) (ci (q y)) unit orth np (nslot (q y)) (hs _ _ hq) (hp _ _ hq) (lp y yk)).2 (vjet y yz).2.2.2
  have boundT:∀ᶠy in f,t (q y)<1 := Eventually.of_forall fun y=>by
    rw [G.threshold (q y)]
    exact (SwitchedFlux.actual_physical_slot_threshold_below_one (G.S (q y))).2.trans_lt (by norm_num)
  obtain ⟨s₀,sp,B,Bp,ray⟩ :=
    (actual_the_original_ADM_receipt_and_same_weak_graph_control_the_radial_drift_of_both_real_signed_currents_in_either_chart
      H D mp mark σ sec C θ G K book a W sub read Bv ce ci hs hp boundT graph).2
  let base:=max 1 (R₀+1)
  have basep:0<base:=zero_lt_one.trans_le (le_max_left _ _)
  let s:=max s₀ (Real.log base)
  have sn:0≤s:=sp.trans (le_max_left _ _)
  have R0s:R₀<Real.exp s := by
    calc
      R₀ < R₀+1 := lt_add_of_pos_right _ zero_lt_one
      _ ≤ base := le_max_right _ _
      _ = Real.exp (Real.log base) := (Real.exp_log basep).symm
      _ ≤ Real.exp s := Real.exp_le_exp.mpr (le_max_right _ _)
  have srcTarget (y:SpaceModel) (hy:Real.exp s≤‖y‖) : y∈k.target := by
    rw [target]
    exact R0s.trans_le hy
  have price :=
    actual_the_same_signed_original_logarithmic_ray_price_is_uniform_in_the_actual_native_hodge_chart
      G k a W iso sub read hs hp s B sn srcTarget
      (fun angle u hu=>(ray 1 (by simp) angle s (le_max_left _ _)).1 u hu)
  refine ⟨W,eps,hand,coords,iso,read,Real.exp s,(by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr sn),B,Bp,?_⟩
  intro y hy
  let x:=W.symm y
  have Wx : W x=y:=W.apply_symm_apply y
  have rx : ‖x‖=‖y‖:=(iso x).symm.trans (congrArg norm Wx)
  have hx:x∈k.target:=srcTarget x (rx.symm ▸ hy)
  have qx : C.chart a (k.symm x)=y:=by
    rw [read _ (k.map_target hx),k.right_inv hx,Wx]
  refine ⟨qx ▸ (C.chart a).map_source (sub (k.map_target hx)),?_,price y hy⟩
  intro i j
  have wy:W y∈k.target := srcTarget (W y) ((iso y).symm ▸ hy)
  have near:∀ᶠz in 𝓝 y,W z∈k.target :=
    W.continuous.continuousAt.eventually (k.open_target.mem_nhds wy)
  exact near.mono (fun z zh=>metric z zh i j)
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.actual_the_one_original_final_harmonic_height_and_Gauss_book_produce_the_native_radial_Maxwell_price_in_either_Hodge_hand
