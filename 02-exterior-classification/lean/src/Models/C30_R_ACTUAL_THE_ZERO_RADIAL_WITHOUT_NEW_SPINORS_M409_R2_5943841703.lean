import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIC_DIRAC_BRANCH_WITH_EITHER_ADM_CHART_HAND_PRODUCES_ALL_DISTINCT_PHYSICAL_INNER_CENTERS_THE_WHOLE_UNPHASED_GLOBAL_METRIC_AND_MAXWELL_AND_THE_PUBLISHED_CLASSIFICATION_M383_R2
import TOD2_C30R_ACTUAL_THE_ORIGINAL_SECOND_ERNST_SCALAR_IS_SMOOTH_ON_THE_WHOLE_TRUE_HORIZONTAL_ATLAS_AND_ITS_CONSTANT_RADIAL_RENORMALIZATION_PRESERVES_THE_SAME_IMPROVED_SPINOR_M384

/-! The already constructed original logarithmic Dirac book is consumed
without choosing a different spinor in the static branch. The negation of
the other original alternative forces zero radial constant and extreme
normalized charge. The sole logarithmic adjustment is a constant; the
physical chart, local spinor and both Faraday components are preserved. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 10000000

theorem kn_actual_the_complement_of_the_original_non_MP_parameter_alternative_classifies_the_same_genuine_exterior_from_its_existing_unshifted_harmonic_Dirac_book_and_no_second_spinor
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mass:0<D.sameADMMass) (r:ℝ) (rc:D.cutRadius<r) (rp:0<r)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    letI:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
    letI:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
    let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
    let p:=fun q=> -(V q).re
    let far:=D.A.toPhysicalChart
    let Qe:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm true) τ far.orientation r
    let Qm:=restActualPhysicalOrientedFarSphericalAverage (far.twoForm false) τ far.orientation r
    let Q:=((Qe:ℂ)-Complex.I*(Qm:ℂ))/(D.sameADMMass:ℂ)
    let cl:=actualRecoveryOriginalSectionClock H D σ
    let dt:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>mfderiv STModel RModel cl z
    let p₄:=fun z:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D z)).re
    let f:=fun z:M=>(1+(p₄ z)⁻¹)⁻¹
    let seed:MetricField M:=fun x=>
      let df:TVec x→L[ℝ]ℝ:=mfderiv STModel RModel f x
      df.smulRight (dt x)-(dt x).smulRight df
    let c:=Complex.mk (Real.cos θ) (Real.sin θ)
    ∀{t R:OrbitSpace H.flow H.outside→ℝ} {E₀ Z:RestActualSpatialDivergenceField C}
      (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z) (K:OrbitSpace H.flow H.outside→M3),
    let N:=fun q=>(G.S q).n
    let u:=fun q=>Real.log (N q)
    (∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,(G.S q).p=p q) → (∀q,defectQuadratic (G.S q)=0) →
    ∀d:ℝ,0≤d → (∀q,(p q)^2-(N q)^2=d^2 ∧ 0<p q) →
    ¬(1-(Real.sqrt (Complex.normSq Q))^2-d^2≠0 ∨ 0<d) →
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C (fun q=>(σ q).val)
      (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q y) →
    let height:=fun q=>Real.log (p q+N q)
    let a:=fun q y=>(N ((C.chart q).symm y))⁻¹ • fderiv ℝ (p ∘ (C.chart q).symm) y
    restActualSpatialWrittenSmooth C N →
    (∀q y,y∈(C.chart q).target→HasFDerivAt (height ∘ (C.chart q).symm) (a q y) y ∧
      actualRecoveryDensityLaplace (C.metric q) (height ∘ (C.chart q).symm) y=0) →
    ∀(pLip:NNReal),pLip<1 → LipschitzWith pLip (normOriginalRestHarmonicSpatialDisplacement D.u) →
    ∀(o:OrbitSpace H.flow H.outside)(Rout:ℝ),
    (∀b c x,x∈(C.chart b).source∩(C.chart c).source→ContDiffAt ℝ ∞ (C.transition b c) (C.chart b x)) →
    (∀b x,x∈(C.chart b).target→∀i j,C.metric b x i j=C.metric b x j i) →
    (∀b x,x∈(C.chart b).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric b x) v) →
    (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C height q)) →
    ∀{k:ℕ}{Ω:Type*}[TopologicalSpace Ω][CompactSpace Ω][Nonempty Ω]
      (ends:ActualRecoveryOriginalCylinderEnds C (fun q=>Real.exp (u q)) (C.chart o).symm Rout k Ω),
    ∀(e₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (r₀:ℝ),
    e₀.target={z|r₀<‖z‖} → (C.chart o=e₀ ∨ C.chart o=knActualReflectedPhysicalOrbitChart e₀) →
    (∀y∈e₀.target,(D.product (0,e₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) →
    ContMDiffOn NativeSpaceModel CutModel ∞ e₀.symm e₀.target →
    Complex.normSq Q=1 ∧
      (∀q y,y∈(C.chart q).target→HasFDerivAt (u ∘ (C.chart q).symm) (a q y) y ∧ actualRecoveryDensityLaplace (C.metric q) (u ∘ (C.chart q).symm) y=0) ∧
      ∃(P:MPCenters k)(Fwd:ChartDiffeo H.outside (MPregion P))(angle:ℝ)(e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
        (angle=θ ∨ angle= -θ) ∧ MatchesMPInAt H P D.a⁻¹ angle Fwd ∧ e.source=univ ∧ e.target=(range P.mpActualEuclideanCenter)ᶜ ∧
        (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(N q)⁻¹) ∧
        (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
        (∀q t,Fwd.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧ ExteriorClassificationConclusion H := by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q cl dt p₄ f seed c t Rc E₀ Z G K N u src preg zero d d₀ rad alternative phase ss ce ci cm height a ns harmonic pLip psmall shear o Rout tr sy po sameSpin k Ω _ _ _ ends e₀ r₀ rawTar parity cut rawSmooth
  have dz : d=0 := le_antisymm (le_of_not_gt (fun hd=>alternative (Or.inr hd))) d₀
  have gap(q):(p q)^2-(N q)^2=0 ∧ 0<p q := ⟨by simpa [dz] using (rad q).1,(rad q).2⟩
  have extreme : Complex.normSq Q=1 := by
    have b : 1-(Real.sqrt (Complex.normSq Q))^2-d^2=0 := by
      by_contra w
      exact alternative (Or.inl w)
    rw [Real.sq_sqrt (Complex.normSq_nonneg Q),dz] at b
    linarith only [b]
  have npos(q):0<N q := by
    have w:0≤N q := (G.S q).lapse_nonneg
    by_contra! hn
    have nr:N q=0 := le_antisymm hn w
    have g:=(gap q).1
    rw [nr] at g
    nlinarith only [g,sq_pos_of_pos (gap q).2]
  have pn(q):p q=N q := by
    have eq:(p q-N q)*(p q+N q)=0 := by nlinarith only [(gap q).1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (add_pos (gap q).2 (npos q)).ne')
  have unshift(q):height q=Real.log 2+u q := by
    change Real.log (p q+N q)=Real.log 2+Real.log (N q)
    rw [pn q,←two_mul,Real.log_mul (by norm_num : (2:ℝ)≠0) (npos q).ne']
  have us:restActualSpatialWrittenSmooth C u := fun b=>
    (ns b).log (fun y _=>(npos ((C.chart b).symm y)).ne')
  have spin(q):Nonempty (ActualLocalImprovedLimitAtPoint C u q) := by
    obtain ⟨A⟩:=sameSpin q
    obtain ⟨B,_,_,_⟩:=kn_actual_adding_a_physical_constant_to_the_radial_logarithm_does_not_change_any_improved_spinor_its_chart_its_domain_or_its_positive_value
      C height u (Real.log 2) unshift us q A
    exact ⟨B⟩
  have fields(q):(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0 := by
    obtain ⟨_,ev,bv,_,mv⟩:=actual_zero_defect_fields _ (zero q)
    exact ⟨ev,bv,mv⟩
  exact kn_actual_the_genuine_radial_zero_and_extreme_charge_branch_classifies_the_full_original_exterior_with_all_its_true_signed_dyonic_fields_and_marked_ends_regardless_of_the_native_Hodge_chart_handedness
    H D mass r rc rp σo σ os sec n un la C orient θ G K src preg fields gap (Or.inl extreme)
    phase ss ce ci cm ns (fun q y hy=>(harmonic q y hy).1) (fun q y hy=>(harmonic q y hy).2)
    pLip psmall shear o Rout tr sy po spin ends e₀ r₀ rawTar parity cut rawSmooth
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_complement_of_the_original_non_MP_parameter_alternative_classifies_the_same_genuine_exterior_from_its_existing_unshifted_harmonic_Dirac_book_and_no_second_spinor
