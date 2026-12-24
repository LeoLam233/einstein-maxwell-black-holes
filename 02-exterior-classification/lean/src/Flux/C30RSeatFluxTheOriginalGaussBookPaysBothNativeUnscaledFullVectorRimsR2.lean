import _native_ldh_flux_15.C30RSeatFluxSamePhysicalADMFieldWorksForBothSignedGrowingRayOrders

/-! On the true old ADM chart, the final physical rank-one graph and its
actual Maxwell and Gauss data give the *full* signed vector error, not
only its contraction against the radial derivative. No spin test or
normal is selected at this stage. Mass dilation is confined to the
algebraic comparison, and returned to the same original observer. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 RestHarmonic SpinClifford SpinEnd
  SpinEnd.C30RSeatSpin SwitchedFlux PairedGeometry StationaryRotation StationaryTransform
  StationaryRicci ChartCovariance Recovery KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30r_same_normalized_physical_cartesian_rows_control_all_signed_vector_errors
    {Z₀:Type*} {f:Filter Z₀} (gC:SpatialCov2) (TV ZV:Z₀→SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:Z₀→ActualPairSlot) (E X:Z₀→V3) (y:Z₀→SpaceModel) (L:ℝ) (Lp:1≤L)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (src:∀ᶠx in f,PhysicalPotGradLocalRows gC (TV x) (ZV x) Er Φ β Λ (S x) (E x) (X x) (y x) L) :
    ∀s:ℝ,|s|≤1→Tendsto (fun x=>Λ (y x) •
      (EStar (S x) (E x) (-(actualWeakErnstP Er (y x)).im)-(s/2) • cross3 (X x) (S x).c)-
        actualNativeFrameD gC Λ (y x)) f (𝓝 0) := by
  let r:=fun x=>‖y x‖
  let q:=fun x=>actualSpinOuterWeakRimAllowance (r x)
  let η:=fun x=>40*L^2*q x/r x
  let P:=fun z=>(actualWeakErnstP Er z).re
  let b:=fun z=> -(actualWeakErnstP Er z).im
  let a:=fun z=>(actualWeakErnstC Er Φ z).re
  let j:=fun z=>(actualWeakErnstC Er Φ z).im
  let d:=fun F x=>actualNativeFrameD gC F (y x)
  have L0:0≤L:=zero_le_one.trans Lp
  have lap:∀ᶠx in f,0≤Λ (y x) ∧ Λ (y x)≤L*r x:=src.mono (fun x h=>⟨(div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans h.lower,h.upper⟩)
  obtain ⟨budget,etaL,smallFlux⟩:=actual_spin_one_explicit_genuine_radius_absorbs_the_weak_graph_loss_the_log_Ernst_prices_and_the_unscaled_two_field_error r (fun x=>Λ (y x)) L Lp far lap
  have lf:Tendsto (fun x=>Λ (y x)) f atTop:=by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [far.eventually_ge_atTop (2*u),src] with x hr c;linarith only [hr,c.lower]
  have reg:∀ᶠx in f,PhysicalPotGradSmallTiltAt (S x) (E x) (X x) (d Λ x) (d P x) (d b x) (d a x) (d j x) (Λ (y x)) (b (y x)) (η x) (18*L):=by
    filter_upwards [src,budget,lf.eventually_ge_atTop 1] with x z B hl
    obtain ⟨hr,qp,qr,lq,slope,half⟩:=B
    obtain ⟨G,γ,V,v,xc,w,wp,unit,inv,gg,raise,vs,graph,shift,lapse,pressure,native⟩:=z.graph.chart
    have r0:0<r x:=zero_lt_one.trans_le hr
    have wpL:0<Λ (y x):=zero_lt_one.trans_le hl
    have u0:0≤L*q x/(r x)^2:=by have Q:=zero_le_one.trans qp;positivity
    have sh:=actual_spin_the_true_graph_slope_bounds_the_normalized_physical_shift_quadratically_without_using_a_lapse_only_comparison (gC (y x)) G γ V v xc (Λ (y x)) w (S x).n (L*q x/(r x)^2) wpL wp u0 unit inv gg raise (fun i=>(vs i).trans slope) graph shift lapse pressure z.sy z.pos
    have mag:5*Λ (y x)*(L*q x/(r x)^2)≤5*L^2*q x/r x:=by
      calc _≤(5*(L*r x))*(L*q x/(r x)^2):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.upper (by norm_num)) u0
           _=_:=by field_simp
    have sh₁:sq3 ((S x).n⁻¹ • X x)≤(5*L^2*q x/r x)^2:=by
      rw [native];exact sh.trans (pow_le_pow_left₀ (by positivity) mag 2)
    exact physical_potgrad_true_jets_pay_the_row_budget gC (y x) Er Φ β (S x) (E x) (X x) Λ L (q x) Lp qp hr qr lq z.hdet z.sy z.pos z.inv z.priced half hl z.lower z.lapse z.re z.first z.second z.square z.ljet z.pjet z.bjet z.ajet z.jjet z.shift sh₁ z.maxwell
  exact physical_potgrad_gives_each_signed_lapse_limit
    S E X (d Λ) (d P) (d b) (d a) (d j) (fun x=>Λ (y x)) (fun x=>b (y x)) η
    (18*L) (by linarith only [Lp]) lf smallFlux reg

theorem actual_physical_original_mass_cartesian_rows_pay_both_unscaled_full_signed_vector_remainders_without_test_amplitudes
    {V:Type*}{f:Filter V} (gC:SpatialCov2) (TV ZV:V→SpaceModel→Tangent)
    (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:V→ActualPairSlot) (ef X:V→V3) (y:V→SpaceModel) (L μ:ℝ) (Lp:1≤L) (μp:0<μ)
    (far:Tendsto (fun x=>‖y x‖) f atTop)
    (old:∀ᶠx in f,PhysicalPotGradOriginalRows
      gC (TV x) (ZV x) Er Φ β Λ (S x) (ef x) (X x) (y x) L μ) :
    ∀s:ℝ,|s|≤1→Tendsto (fun x=>Λ (y x) •
      (EStar (S x) (ef x) (-(actualWeakErnstP Er (y x)).im)-(s/2) • cross3 (X x) (S x).c)-
        actualNativeFrameD gC Λ (y x)) f (𝓝 0) := by
  intro s hs
  let x:=fun j=>μ⁻¹ • y j
  have xy (j:V):μ • x j=y j:=by simp only [x,smul_smul,mul_inv_cancel₀ μp.ne',one_smul]
  have scale:Tendsto (fun j=>‖x j‖) f atTop:=by
    refine tendsto_atTop.mpr (fun a=>?_ )
    filter_upwards [far.eventually_ge_atTop (a*μ)] with j hj
    simpa only [x,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr μp),inv_mul_eq_div,le_div_iff₀ μp] using hj
  let S':=fun j=>actualSpinTheOldPairInOriginalMassUnits μ (S j)
  let g:=fun z=>gC (μ • z)
  let ht:=fun z=>Λ (μ • z)
  let Er':=fun z=>Er (μ • z)
  let Φ':=fun z=>Φ (μ • z)
  have raw:∀ᶠj in f,PhysicalPotGradLocalRows g (fun z=>μ • TV j (μ • z)) (fun z=>μ • ZV j (μ • z))
      Er' Φ' β ht (S' j) (μ • ef j) (X j) (x j) L:=by
    filter_upwards [old] with j hj
    exact physical_potgrad_commutes_with_local_mass_units gC (TV j) (ZV j) Er Φ β Λ (S j) (ef j) (X j) (x j) L μ μp (by rw [xy];exact hj)
  have trueNormalized :=
    c30r_same_normalized_physical_cartesian_rows_control_all_signed_vector_errors g _ _ Er' Φ' β ht S'
      (fun j=>μ • ef j) X x L Lp scale raw s hs
  have egrad:∀ᶠj in f,actualNativeFrameD g ht (x j)=μ • actualNativeFrameD gC Λ (y j):=by
    filter_upwards [old] with j hj
    have dg:DifferentiableAt ℝ Λ (μ • x j):=by rw [xy];exact hj.ljet
    simpa only [g,ht,xy] using actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad gC Λ μ (x j) dg
  have Eqt (j:V):actualWeakErnstP Er' (x j)=actualWeakErnstP Er (y j):=by simp only [actualWeakErnstP,actualWeakErnstU,Er',xy]
  have limit:=trueNormalized.const_smul μ⁻¹
  rw [smul_zero] at limit
  apply limit.congr'
  filter_upwards [egrad] with j d
  let b:= -(actualWeakErnstP Er (y j)).im
  obtain ⟨_,_,_,es,zs,_⟩ :=
    actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields (S j) (ef j) (X j) b μ
  have both :
      EStar (S' j) (μ • ef j) b-(s/2) • cross3 (X j) (S' j).c =
        μ • (EStar (S j) (ef j) b-(s/2) • cross3 (X j) (S j).c) := by
    dsimp only [S']
    rw [es,zs,smul_sub,smul_comm (s/2:ℝ) μ]
  change μ⁻¹ • (ht (x j) •
      (EStar (S' j) (μ • ef j) (-(actualWeakErnstP Er' (x j)).im)-
        (s/2) • cross3 (X j) (S' j).c)-actualNativeFrameD g ht (x j))=_
  rw [Eqt,d]
  change μ⁻¹ • (Λ (μ • x j) •
    (EStar (S' j) (μ • ef j) b-(s/2) • cross3 (X j) (S' j).c)-
       μ • actualNativeFrameD gC Λ (y j))=_
  rw [xy,both,smul_comm (Λ (y j)) μ,←smul_sub,smul_smul,inv_mul_cancel₀ μp.ne',one_smul]

local notation "ST" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace ST M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_the_same_final_original_Gauss_book_and_real_harmonic_mark_pay_both_full_unscaled_Maxwell_vector_remainders_before_any_growing_spinor
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) {R₀:ℝ} {k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (mark:JointOriginalHarmonicMark H D R₀ k)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (θ:ℝ)
    {t b₀:OrbitSpace H.flow H.outside→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t b₀ E Z) (K:OrbitSpace H.flow H.outside→M3)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (a:OrbitSpace H.flow H.outside) (L₀:SpaceModel≃L[ℝ]SpaceModel)
    (sub:k.source⊆(C.chart a).source) (read:∀q∈k.source,C.chart a q=L₀ (k q))
    (A:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let f:=Filter.comap (fun y:SpaceModel=>‖y‖) atTop
    let q:=fun y:SpaceModel=>k.symm y
    let g:=originalSelectedHarmonicMetric C k
    let Q:=fun y=>(originalSelectedHarmonicTriad C k y).transpose
    let L:=trueOuterErnstLapse H τ D
    let γ:=fun y=>restActualPhysicalOrbitMetric D.A.toPhysicalChart.metric (restTimeWrittenSlice τ y)
    let En:=fun y=>actualSpinCoframe (g y) *ᵥ (L₀.symm (E.vector a (L₀ y))).ofLp
    let Zn:=fun y=>actualSpinCoframe (g y) *ᵥ (L₀.symm (Z.vector a (L₀ y))).ofLp
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric p z) v) →
    (∀ᶠy in f,t (q y)<1) →
    (∀ᶠy in f,ActualGraphOnMeasuredOpticalMetric (γ y) (g y) (L y) (G.S (q y)).n
       (Q y *ᵥ G.X (q y)) A ‖D.sameADMMass⁻¹ • y‖) →
    ∀s:ℝ,|s|≤1→Tendsto (fun y=>L y • (En y-(s/2) • Zn y)-
      actualNativeFrameD g L y) f (𝓝 0) := by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro f q g Q L γ En Zn cs cis sym pd tm graph s hs
  have far:Tendsto (fun y:SpaceModel=>‖y‖) f atTop:=tendsto_comap
  let sf:=fun y=>changePairedFrame (Q y) (G.S (q y))
  let ef:=fun y=>Q y *ᵥ G.fE (q y)
  let xf:=fun y=>signedComparisonShift (Q y) (G.X (q y))
  let phase:=Complex.mk (Real.cos θ) (Real.sin θ)
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  let Er:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
  let Φ:=fun z=>phase*D.A.toPhysicalChart.complexPotential (restTimeWrittenSlice τ z)
  have unit:Complex.normSq phase=1:=by
    simpa [phase,Complex.normSq_apply,pow_two] using Real.cos_sq_add_sin_sq θ
  have target:∀ᶠy in f,y∈k.target:=(far.eventually_gt_atTop R₀).mono (fun _ z=>by rw [mark.1];exact z)
  have data:∀ᶠy in f,
      ((∀i j,g y i j=g y j i) ∧ (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (g y) v)) ∧
      OriginalOpticalScalarRimAt γ g Er Φ L (sf y) (ef y) (xf y) y A D.sameADMMass ∧
      G.b (q y)= -(actualWeakErnstP Er y).im ∧ (Q y).transpose*Q y=1 := by
    filter_upwards [target,graph] with y hy gj
    have hq:C.chart (q y) (q y)∈(C.chart (q y)).target :=
      (C.chart (q y)).map_source (C.memSource (q y))
    obtain ⟨s,p,rows,bq,ort,_⟩:=the_true_optical_graph_gives_all_ADM_scalar_flux_inputs_in_either_orientation_of_the_measured_frame
      H D mark σ sec C θ y hy (G.S (q y)) (K (q y)) (G.fE (q y)) (G.X (q y)) (G.db (q y)) (G.b (q y)) A
      (book _) (cs _) (cis _) (sym _ _ hq) (pd _ _ hq) gj
    exact ⟨⟨s,p⟩,rows,bq,ort⟩
  obtain ⟨TV,ZV,β,B,two,locals⟩:=
    the_original_graph_and_its_measured_fields_give_the_full_true_spherical_radial_data_without_any_test_amplitudes
    H τ D mp phase unit id g sf ef xf A far (data.mono (fun _ d=>d.1)) (data.mono (fun _ d=>d.2.1))
  have vec :=
    actual_physical_original_mass_cartesian_rows_pay_both_unscaled_full_signed_vector_remainders_without_test_amplitudes
      g TV ZV Er Φ β L sf ef xf id B D.sameADMMass (by linarith only [two]) mp far locals s hs
  apply vec.congr'
  filter_upwards [target,tm,data] with y hy ty dy
  obtain ⟨Eread,Zread⟩:=actual_the_individual_same_EStar_and_Z_are_their_literal_original_ADM_vectors_in_either_Hodge_hand
    G k a L₀ sub read y hy ty sym pd
  have Cread:cross3 (xf y) (sf y).c=Zn y := by
    change cross3 (signedComparisonShift (Q y) (G.X (q y))) (Q y *ᵥ (G.S (q y)).c)=Zn y
    rw [←every_true_orthogonal_triad_transports_the_same_physical_cross_through_its_signed_comparison_shift _ dy.2.2.2,Zread]
  have Start:EStar (sf y) (ef y) (G.b (q y))=En y := by
    change EStar (sf y) (ef y) (G.b (q y)) =
      actualSpinCoframe (originalSelectedHarmonicMetric C k y) *ᵥ (L₀.symm (E.vector a (L₀ y))).ofLp
    rw [←Eread]
    unfold EStar
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul] <;> rfl
  change L y • (EStar (sf y) (ef y) (-(actualWeakErnstP Er y).im)-
    (s/2) • cross3 (xf y) (sf y).c)-actualNativeFrameD g L y=_
  rw [←dy.2.2.1,Start,Cread]

end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.actual_physical_original_mass_cartesian_rows_pay_both_unscaled_full_signed_vector_remainders_without_test_amplitudes
#print axioms EMClassification.Tod3.C30RSeatFlux.actual_the_same_final_original_Gauss_book_and_real_harmonic_mark_pay_both_full_unscaled_Maxwell_vector_remainders_before_any_growing_spinor
