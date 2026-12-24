import C30RSeatSpin.OriginalPhysicalTheFinalGraphInItsOwnUnscaledHarmonicADMEndHasUniformFullIntrinsicCurvatureFromItsTwoPreliminaryHeightJetsR2
import C30RSeatSpin.OriginalPhysicalTheSameHarmonicADMTailPaysItsActualLogarithmicGradientBothOriginalCurrentsAndEveryLateSlabR2
import C30RSeatSpin.OriginalPhysicalTheSameUnscaledIntrinsicCurvatureSurvivesItsTrueSignedADMHodgeChartR3
import _native_ldh_flux_15.C30RSeatFluxTheOneFinalPhysicalGraphPaysAllNativeOuterDiracInputs

/-! One actual final graph supplies every measured unbounded Dirac
end price in its original ADM end and on the same unreflected Gauss
and spin book, with or without the actual Hodge sign in the chosen
spatial chart. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Matrix MeasureTheory Tod4 RestHarmonic RestNewton
open SpinClifford SpinEnd SpinWeak SpinRegularization PairedGeometry Recovery ChartCovariance SwitchedFlux SpatialChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 30000000 in
theorem the_same_actual_final_harmonic_ADM_end_owns_all_five_measured_Dirac_prices_without_an_independent_scalar_or_field_estimate
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (D : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<D.sameADMMass)
    [MeasurableSpace (OrbitSpace H.flow H.outside)] [BorelSpace (OrbitSpace H.flow H.outside)]
    [Nonempty (OrbitSpace H.flow H.outside)] [SecondCountableTopology (OrbitSpace H.flow H.outside)]
    (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (Fs : ActualC30RMarkedSpinLift C)
    (p : OrbitSpace H.flow H.outside) (phase : ℝ)
    {t R : OrbitSpace H.flow H.outside→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K : OrbitSpace H.flow H.outside→M3) (η : (z : M)→TVec z)
    (book : ∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C phase q (G.S q)
      (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    {R₀ : ℝ} (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (view : C.chart p=k ∨ C.chart p=knActualReflectedPhysicalOrbitChart k)
    (dom : k.target={y | R₀<‖y‖}) (cofinal : D.productRadius≤R₀)
    (cut : ∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (O : Set (OrbitSpace H.flow H.outside)) (Oo : IsOpen O) (Osub : O⊆k.source)
    (d : OrbitSpace H.flow H.outside→ℝ) (rad : ∀q∈O,d q=Real.log ‖k q‖)
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N := fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let u := fun y=>(D.a⁻¹)⁻¹*(D.product.symm (σ (k.symm y))).1-vInf
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,y∈(C.chart q).target→∀i j,C.metric q y i j=C.metric q y j i) →
    (∀q y,y∈(C.chart q).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric q y) x) →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q,∀w:TangentSpace CutModel q,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q w)=0) →
    (∀q,0<N q) → (∀q,(G.S q).n=N q) →
    ContDiffOn ℝ ∞ u {x : SpaceModel | SPre<‖x‖} →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀ y : SpaceModel,RPre<‖y‖ →
      |graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀ i j : Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) y|≤
        APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    ∃ T V Grad Emax Zmax Smax : ℝ,0≤V ∧
      (∀s≥T,C.volume {q | q∈O ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
      ∀q∈O,T≤d q→
        let w := Fs.nativeScalarGradient q (d ∘ (C.chart q).symm) (C.chart q q)
        SpinClifford.dot w w≤Grad ∧ |E.pairing d q|≤Emax ∧ |Z.pairing d q|≤Zmax ∧
          |actualNativeFullScalarCurvature (C.metric q) (C.chart q q)|≤Smax := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ met N u kc ki ss ce ci hs hp un orth np nslot us uj src
  letI : T2Space (OrbitSpace H.flow H.outside) := H.actualOutsideOrbitT2
  letI : LocallyCompactSpace (OrbitSpace H.flow H.outside) := ChartedSpace.locallyCompactSpace (H:=SpaceModel) _
  obtain ⟨W,ε,sgn,cols,iso,read,⟨rm,rm1,B,B0,rim⟩,seed,err,cal⟩ :=
    actual_the_one_final_primitive_and_original_Maxwell_book_pay_all_infinity_prices_for_its_native_growing_spinor
      H D mp σ sec C p phase G K η book k view dom cofinal cut
      vInf SPre RPre APre Ap nPre kc ki ss ce ci hs hp un orth np nslot us uj src
  have sub : O⊆(C.chart p).source := by
    rcases view with same|reverse
    · rwa [same]
    · rw [reverse];exact fun q hq=>⟨Osub hq,mem_univ _⟩
  have radius (q : OrbitSpace H.flow H.outside) (hq : q∈O) : d q=Real.log ‖C.chart p q‖ := by
    rw [rad q hq,read q (Osub hq),iso]
  obtain ⟨T,V,A,Bcur,V0,slab,rows⟩ :=
    the_original_ADM_optical_height_and_its_two_signed_vector_limits_pay_both_separate_physical_log_derivatives_and_the_actual_late_volume
      H τ D mp C Fs E Z p O Oo sub d radius rm (fun y hy=>(rim y hy).1)
      (hs p) (hp p) W ε sgn cols seed.1 cal err
  obtain ⟨r,_,Smax,S0,reg,geom,curv⟩ :=
    the_actual_final_section_on_its_one_original_harmonic_ADM_mark_has_uniform_true_intrinsic_curvature_with_its_own_two_preliminary_height_jets
      H D mp σ sec C phase G.S K G.fE G.X G.db G.b η book R₀ k dom cofinal cut
      vInf SPre RPre APre Ap nPre kc ki ss ce ci hs hp un orth np nslot us uj src
  let R := max r rm
  have RR : 1≤R := rm1.trans (le_max_right _ _)
  have rR : r≤R := le_max_left _ _
  have mR : rm≤R := le_max_right _ _
  have scalar := the_actual_unscaled_ADM_intrinsic_curvature_is_unchanged_in_the_same_original_signed_Hodge_mark
    (originalSelectedHarmonicMetric C k) (C.metric p) W ε sgn cols iso R Smax
    (fun i j=>(reg i j).mono (fun _ hy=>rR.trans_lt hy))
    (fun y hy=>(geom y (rR.trans_lt hy)).1) (fun y hy=>(geom y (rR.trans_lt hy)).2)
    (fun y hy=>curv y (rR.trans_lt hy)) (fun y hy=>(rim y (mR.trans hy.le)).2.1)
  have chartSmooth (a b : OrbitSpace H.flow H.outside) :
      ContDiffOn ℝ ∞ (C.transition a b) (C.spinOverlap a b) := by
    let U : Set SpaceModel := C.spinOverlap a b
    have Ua : U⊆(C.chart a).target := fun _ h=>h.1
    have Ub : MapsTo (C.chart a).symm U (C.chart b).source := fun _ h=>h.2
    exact contMDiffOn_iff_contDiffOn.mp ((ce b).comp ((ci a).mono Ua) Ub)
  let T' := max T (Real.log (R+1))
  refine ⟨T',V,A,Bcur,4*Bcur,Smax,V0,
    fun s hs=>slab s ((le_max_left _ _).trans hs),fun q qo qt=>?_⟩
  have based := rows q qo ((le_max_left _ _).trans qt)
  have hlog : Real.log (R+1)≤Real.log ‖C.chart p q‖ := by
    rw [←radius q qo]
    exact (le_max_right _ _).trans qt
  have bR : 1<R+1 := by linarith only [RR]
  have yp : 0<‖C.chart p q‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg (C.chart p q))
    rw [he,Real.log_zero] at hlog
    exact (not_le_of_gt (Real.log_pos bR)) hlog
  have deep : R<‖C.chart p q‖ := (by linarith only [RR] : R<R+1).trans_le
    ((Real.log_le_log_iff (zero_lt_one.trans bR) yp).mp hlog)
  have ec := actual_spatial_atlas_scalar_recharts C chartSmooth
    (fun a y hy=>Matrix.ext (fun i j=>hs a y hy j i)) hp q p q ⟨C.memSource q,sub qo⟩
  exact ⟨based.1,based.2.1,based.2.2,by rw [ec];exact (scalar _ deep).2⟩

#print axioms the_same_actual_final_harmonic_ADM_end_owns_all_five_measured_Dirac_prices_without_an_independent_scalar_or_field_estimate
end
end EMClassification.Tod3.C30RSeatFlux
