import TOD2_C30R_ACTUAL_THE_ORIGINAL_STATIC_DIRAC_BRANCH_WITH_EITHER_ADM_CHART_HAND_PRODUCES_ALL_DISTINCT_PHYSICAL_INNER_CENTERS_THE_WHOLE_UNPHASED_GLOBAL_METRIC_AND_MAXWELL_AND_THE_PUBLISHED_CLASSIFICATION_M383_R2
import TOD2_C30R_ACTUAL_THE_ORIGINAL_SECOND_ERNST_SCALAR_IS_SMOOTH_ON_THE_WHOLE_TRUE_HORIZONTAL_ATLAS_AND_ITS_CONSTANT_RADIAL_RENORMALIZATION_PRESERVES_THE_SAME_IMPROVED_SPINOR_M384
import TOD2_C30R_ACTUAL_THE_SAME_REGISTERED_STATIC_DEVELOPMENT_AND_ITS_TRUE_MARKED_INNER_LIMITS_GIVE_THE_ENTIRE_ORIGINAL_DYONIC_CLASSIFICATION_M463 
/-! Static case of the actual zero-price Dirac book. Its original inverse
Ernst and Faraday, the constant shift of the SAME improved spinors and
the true Atlas Gram are consumed once. The resulting optical map is
then passed back to the named physical collars to measure its limits.
In particular this does not make independent cylinder metric bounds
or put a new clock/Maxwell field on a physical horizon. -/

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open MeasureTheory EMClassification.PairedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold ENNReal
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 18000000

theorem kn_actual_the_true_static_Dirac_branch_builds_one_physical_optical_development_then_classifies_using_only_the_actual_limits_of_that_same_development_on_named_ends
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
    (∀q,(p q)^2-(N q)^2=0 ∧ 0<p q) → Complex.normSq Q=1 →
    c=restActualChargeNormalizingPhase Q →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q y,C.metric q y=knActualOriginalSectionIntrinsicMetric C (fun q=>(σ q).val)
      (knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ) q y) →
    let height:=fun q=>Real.log (p q+N q)
    let a:=fun q y=>(N ((C.chart q).symm y))⁻¹ • fderiv ℝ (p ∘ (C.chart q).symm) y
    restActualSpatialWrittenSmooth C N →
    (∀q y,y∈(C.chart q).target→HasFDerivAt (height ∘ (C.chart q).symm) (a q y) y) →
    (∀q y,y∈(C.chart q).target→actualRecoveryDensityLaplace (C.metric q) (height ∘ (C.chart q).symm) y=0) →
    ∀(pLip:NNReal),pLip<1 → LipschitzWith pLip (normOriginalRestHarmonicSpatialDisplacement D.u) →
    ∀(o:OrbitSpace H.flow H.outside)(Rout:ℝ),
    (∀b c x,x∈(C.chart b).source∩(C.chart c).source→ContDiffAt ℝ ∞ (C.transition b c) (C.chart b x)) →
    (∀b x,x∈(C.chart b).target→∀i j,C.metric b x i j=C.metric b x j i) →
    (∀b x,x∈(C.chart b).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric b x) v) →
    (∀q,Nonempty (ActualLocalImprovedLimitAtPoint C height q)) →
    ∀{k:ℕ}{Ω:Type*}[TopologicalSpace Ω][CompactSpace Ω][Nonempty Ω],
    ∀(e₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (r₀:ℝ),
    e₀.target={z|r₀<‖z‖} → (C.chart o=e₀ ∨ C.chart o=knActualReflectedPhysicalOrbitChart e₀) →
    (∀y∈e₀.target,(D.product (0,e₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) →
    ContMDiffOn NativeSpaceModel CutModel ∞ e₀.symm e₀.target →
    (∀Y:OrbitSpace H.flow H.outside→SpaceModel,IsLocalHomeomorph Y →
       (∀b y,y∈(C.chart b).target→ContDiffAt ℝ ∞ (Y∘(C.chart b).symm) y ∧
         (actualNativeSpatialJacobian (Y∘(C.chart b).symm) y).transpose*
           actualNativeSpatialJacobian (Y∘(C.chart b).symm) y=
             Real.exp (u ((C.chart b).symm y))^2 • C.metric b y) →
       (∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u seed z) →
       ∃ends:KnActualStaticEndTopologicalReceipt (C.chart o).symm Rout k Ω,
       (∀i,∃pᵢ:SpaceModel,∀W:Set SpaceModel,W∈𝓝 pᵢ→∃S:ℝ,∀s≥S,∀z,Y (ends.cylinder i (s,z))∈W) ∧
       (∀i ε,0<ε→∃S:ℝ,∀s≥S,∀z,N (ends.cylinder i (s,z))<ε) ∧
       (∀L:ℝ,∃S:ℝ,∀y:SpaceModel,S≤‖y‖→L<p ((C.chart o).symm y))) →
    (∀q y,y∈(C.chart q).target→HasFDerivAt (u ∘ (C.chart q).symm) (a q y) y ∧
      actualRecoveryDensityLaplace (C.metric q) (u ∘ (C.chart q).symm) y=0) ∧
    ∃ (Y:OrbitSpace H.flow H.outside→SpaceModel)
      (ends:KnActualStaticEndTopologicalReceipt (C.chart o).symm Rout k Ω)
      (P:MPCenters k) (Fwd:ChartDiffeo H.outside (MPregion P)) (φ:ℝ)
      (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel),
      (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P D.a⁻¹ φ Fwd ∧ e.source=univ ∧
      e.target=(range P.mpActualEuclideanCenter)ᶜ ∧ (∀q,e q=Y q) ∧ (∀q,P.mpActualSameEuclideanHarmonicDeviation (e q)=(N q)⁻¹) ∧
      (∀i V,V∈𝓝 (P.mpActualEuclideanCenter i)→∃B,∀s≥B,∀z,e (ends.cylinder i (s,z))∈V) ∧
      (∀q t,Fwd.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (e q)) ∧
      (∀x∈H.outside,∀t,Fwd.toFun (H.flow.eval t x)=Fwd.toFun x+(t/D.a⁻¹) • eAxis 0) ∧
      ExteriorClassificationConclusion H := by
  classical
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:MeasurableSpace (OrbitSpace H.flow H.outside):=borel (OrbitSpace H.flow H.outside)
  let _:BorelSpace (OrbitSpace H.flow H.outside):=⟨rfl⟩
  intro V p far Qe Qm Q cl dt p₄ f seed c t Rc E₀ Z G K N u src preg noCost gap extreme phase ss ce ci cm height a ns dh lap pLip psmall shear o Rout tr sy po oldSpin k Ω _ _ _ e₀ r₀ rawTar parity cut rawSmooth tails
  have npos(q):0<N q:=by
    have w:0≤N q:=(G.S q).lapse_nonneg
    by_contra! hn
    have nr:N q=0:=le_antisymm hn w
    have g:=(gap q).1
    rw [nr] at g
    nlinarith only [g,sq_pos_of_pos (gap q).2]
  have pn(q):p q=N q:=by
    have fac:(p q-N q)*(p q+N q)=0:=by nlinarith only [(gap q).1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (add_pos (gap q).2 (npos q)).ne')
  have rads(q):(p q)^2-(N q)^2=0 ∧ 0<p q ∧ 0<N q:=⟨(gap q).1,(gap q).2,npos q⟩
  have zero(q):(G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).magnetic=0 := by
    obtain ⟨_,ev,bv,_,mv⟩:=actual_zero_defect_fields _ (noCost q)
    exact ⟨ev,bv,mv⟩
  have native:=kn_actual_the_same_double_zero_Dirac_branch_produces_the_whole_physical_premodel_rank_one_metric_Maxwell_and_rotation_book_in_its_own_registered_orbit_atlas_without_an_independent_old_tensor_or_electric_seed H D mass r rc rp σo σ os sec n un la C orient θ G K src preg zero rads extreme phase ss ce ci cm
  have hlog(q):height q=Real.log 2+u q:=by
    change Real.log (p q+N q)=Real.log 2+Real.log (N q)
    rw [pn q,←two_mul,Real.log_mul (by norm_num: (2:ℝ)≠0) (npos q).ne']
  have us:∀b,ContDiffOn ℝ ∞ (u ∘ (C.chart b).symm) (C.chart b).target:=by
    intro b
    exact (ns b).log (fun y _=>(npos ((C.chart b).symm y)).ne')
  have jet(b y)(hy:y∈(C.chart b).target):HasFDerivAt (u ∘ (C.chart b).symm) (a b y) y:=by
    have e:(u ∘ (C.chart b).symm)=fun z=>(height ∘ (C.chart b).symm) z-Real.log 2:=by
      funext z
      show u ((C.chart b).symm z)=height ((C.chart b).symm z)-Real.log 2
      rw [hlog]
      ring
    rw [e]
    exact (dh b y hy).sub_const (Real.log 2)
  have harmonic(b y)(hy:y∈(C.chart b).target):actualRecoveryDensityLaplace (C.metric b) (u ∘ (C.chart b).symm) y=0:=by
    have grad(z)(hz:z∈(C.chart b).target):actualRecoveryGradient (C.metric b) (u ∘ (C.chart b).symm) z=
        actualRecoveryGradient (C.metric b) (height ∘ (C.chart b).symm) z:=by
      simp only [actualRecoveryGradient,(jet b z hz).fderiv,(dh b z hz).fderiv]
    calc
      _=actualRecoveryDensityLaplace (C.metric b) (height ∘ (C.chart b).symm) y:=by
        unfold actualRecoveryDensityLaplace
        apply Finset.sum_congr rfl
        intro i _
        have germ:(fun z=>actualHorizontalChartDensity (C.metric b) z*actualRecoveryGradient (C.metric b) (u ∘ (C.chart b).symm) z i)
            =ᶠ[𝓝 y] (fun z=>actualHorizontalChartDensity (C.metric b) z*actualRecoveryGradient (C.metric b) (height ∘ (C.chart b).symm) z i):=by
          filter_upwards [(C.chart b).open_target.mem_nhds hy] with z hz
          rw [grad z hz]
        rw [germ.fderiv_eq]
      _=0:=lap b y hy
  have cmp(q):ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q ∧ ContMDiffAt NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q q):=⟨(ce q).contMDiffAt ((C.chart q).open_source.mem_nhds (C.memSource q)),(ci q).contMDiffAt ((C.chart q).open_target.mem_nhds ((C.chart q).map_source (C.memSource q)))⟩
  have patch(q):Nonempty (ActualLocalImprovedLimitAtPoint C u q) := by
    obtain ⟨A⟩:=oldSpin q
    obtain ⟨B,_,_,_⟩:=kn_actual_adding_a_physical_constant_to_the_radial_logarithm_does_not_change_any_improved_spinor_its_chart_its_domain_or_its_positive_value C height u (Real.log 2) hlog us q A
    exact ⟨B⟩
  let B:=OrbitSpace H.flow H.outside
  let _ : LocallyPathConnectedSpace B:=ChartedSpace.locallyPathConnectedSpace SpaceModel B
  let _ : SimplyConnectedSpace B:=rest_mass_actual_original_B_simply_connected H τ D
  obtain ⟨Y,Yl,reg⟩:=actual_recovery_one_original_development_from_local_improved_limits C u us tr sy po patch o
  obtain ⟨ends,lim,small,high⟩:=tails Y Yl reg native.2.2
  have inner(i:Fin k)(ε:ℝ)(ε0:0<ε):∃S:ℝ,∀s≥S,∀z,Real.exp (u (ends.cylinder i (s,z)))<ε := by
    obtain ⟨S,hS⟩:=small i ε ε0
    refine ⟨S,fun s hs z=>?_⟩
    change Real.exp (Real.log (N (ends.cylinder i (s,z))))<ε
    rw [Real.exp_log (npos _)]
    exact hS s hs z
  have grow(L:ℝ):∃S:ℝ,∀y:SpaceModel,S≤‖y‖→L<Real.exp (u ((C.chart o).symm y)) := by
    obtain ⟨S,hS⟩:=high L
    refine ⟨S,fun y hy=>?_⟩
    change L<Real.exp (Real.log (N ((C.chart o).symm y)))
    rw [Real.exp_log (npos _)]
    exact (hS y hy).trans_eq (pn _)
  obtain ⟨P,Fwd,φ,e,ph,matchC,es,et,ey,vals,limC,clock,flow,done⟩:=
    kn_actual_one_registered_physical_static_development_and_its_true_original_end_limits_recognize_the_entire_published_einstein_maxwell_exterior_without_independent_cylindrical_speed_assumptions
       H τ D pLip psmall shear C u o Rout e₀ r₀ rawTar parity cut us tr sy po harmonic
       Y Yl reg ends lim inner grow σ sec seed (actualOrientedDual D.orientation H.g seed) native.1 θ native.2.1 native.2.2 cm cmp rawSmooth ss
  refine ⟨fun b y hy=>⟨jet b y hy,harmonic b y hy⟩,Y,ends,P,Fwd,φ,e,ph,matchC,es,et,ey,?_,limC,clock,flow,done⟩
  intro q
  exact (vals q).trans (congrArg (fun v:ℝ=>v⁻¹) (Real.exp_log (npos q)))
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_static_Dirac_branch_builds_one_physical_optical_development_then_classifies_using_only_the_actual_limits_of_that_same_development_on_named_ends
