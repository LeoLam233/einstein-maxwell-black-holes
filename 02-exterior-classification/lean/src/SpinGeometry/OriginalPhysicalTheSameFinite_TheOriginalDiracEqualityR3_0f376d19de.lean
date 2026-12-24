import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_DOC_STATIONARY_ORBIT_IS_PRECONNECTED_AND_THE_GENUINE_SIGNED_SECOND_PROJECTIVE_POTENTIAL_ESCAPES_ON_EVERY_ORIGINAL_SECTION_WITHOUT_AN_INDEPENDENT_MARKED_END_RAW_M117
import C30RSeatSpin.OriginalPhysicalTheActualFinalHarmonicSliceAndOriginalGaussRowsProduceAllGenuineDoubledDiracInfinityInputsR2
import C30RSeatSpin.OriginalPhysicalTheSameSmoothFiniteCollarsPayBothContinuityAndTheNativeInwardJetOfTheirExactWeakDiracBand
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredEndExhaustionPaysTheEntireOriginalGaussScalarBound
import integration_tod3.SpinActualTheSameOriginalHalfAndItsPhysicalReflectionGiveTheZeroDefectWithOnlyTheOriginalEndPrices

/-! If there is a genuine reflecting face, the measured double of
the same original final section needs neither an independent ADM
spinor amplitude nor independent collar derivatives. The original
harmonic final graph pays the end estimates and the actual smooth
signed collar supplies both one-sided weak test laws, with physical
local seeds at its own points. The original Gauss slots survive. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Matrix Tod4 RestHarmonic RestNewton
  SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance SwitchedFlux SpinWeak SpinCompactness SpatialChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 20000000

variable {M S X I Ω Y : Type*}
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace X] [ChartedSpace SpaceModel X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X] [SecondCountableTopology X]
  [IsManifold CutModel ∞ X] [T2Space X] [LocallyCompactSpace X] [NormalSpace X] [SigmaCompactSpace X]
  [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ChartedSpace Y Ω]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_one_real_finite_reflecting_Gauss_double_and_its_original_harmonic_graph_prove_zero_defect_and_return_its_improved_spin_to_the_same_physical_charts
    (O : RestActualOriginalPhysicalEndReceipt H τ) (mp : 0<O.sameADMMass)
    (σ : Q→H.actualOutsideOpen) (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (C : ActualSpatialMetricAtlas Q) (θ : ℝ) {t R : Q→ℝ}
    {E Z : RestActualSpatialDivergenceField C} (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (G₁ : ActualHorizontalPairedFirstGeometry G) (η : (q : M)→TVec q)
    (book : ∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H O σ C θ q (G.S q)
      (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (pRead : ∀q,(G.S q).p=knActualPhysicalOriginalRadialPotential H O q)
    (A : ActualSpatialMetricAtlas X) (F : ActualC30RMarkedSpinLift A) (partition : ActualSpinBorelPartition A)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (chart : ∀q : U,A.chart q.val=actualSpinOriginalChartInThePositiveHalf U Uo e C q)
    (gram : ∀q : U,A.metric q.val=C.metric (e q))
    (sm : ∀q r,ContDiffOn ℝ ∞ (A.transition q r) (A.spinOverlap q r))
    (fw : ∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (bw : ∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sy : ∀p y,y∈(A.chart p).target→∀a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (hand : X→ℝ) (unitHand : ∀x,hand x=1 ∨ hand x= -1)
    (marked : ∀p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p y))
    (compatible : ∀φ : X→ℝ,ContMDiff CutModel RModel ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (ρ : X≃ₜ X) (reflection : ActualNativeSpatialIsometry A ρ) (inv : ∀x,ρ (ρ x)=x)
    (D : ActualSpinEndHeightCover X I) (i : I) (hρ : ∀x,D.height (ρ x)=D.height x)
    (t₀ s : X→ℝ)
    (G' : ActualUnreflectedPhysicalPairedGeometry (t₀∘Subtype.val) (actualSpatialAtlasScalarCurvature A∘Subtype.val)
      (actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E)
      (actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z))
    (G₁' : ActualHorizontalPairedFirstGeometry G')
    (same : ∀q : U,G'.S q=G.S (e q) ∧ G₁'.K q=G₁.K (e q))
    (sameScalar : ∀q : U,actualSpatialAtlasScalarCurvature A q.val=R (e q))
    (wc : Continuous (fun q=>commonDefectWeight (G.S q))) (dc : Continuous (fun q=>defectQuadratic (G.S q)))
    (sc : Continuous s) (ss₀ : restActualSpatialWrittenSmooth A s) (side : U={x|0<s x})
    (anti : ∀x,s (ρ x)= -s x) (ori : IsPreconnected U) (null : A.volume {x:X | s x=0}=0)
    (ι : Ω×ℝ→X) (W : Set (Ω×ℝ)) (Wo : IsOpen W)
    (within : (univ : Set Ω) ×ˢ Icc (0:ℝ) 2⊆W)
    (native : ContMDiffOn ((𝓘(ℝ,Y)).prod RModel) CutModel ∞ ι W)
    (ang : Ω→OpenPartialHomeomorph Ω Y) (angSource : ∀a,a∈(ang a).source)
    (angInv : ∀a,ContMDiffOn (𝓘(ℝ,Y)) (𝓘(ℝ,Y)) ∞ (ang a).symm (ang a).target)
    (cover : ∀x∈U,s x≤2→∃y:Ω,ι (y,s x)=x) (fixed : ∀y,ρ (ι (y,0))=ι (y,0))
    (clock : ∀a r,r∈Icc (0:ℝ) 2→s (ι (a,r))=r)
    (endSequence : ℕ→U) (endN : Tendsto (fun n=>(G'.S (endSequence n)).n) atTop (𝓝 0))
    (V : ℝ) (V₀ : 0≤V)
    (vol : ∀(j : I) (n : ℕ),2≤n→
      A.volume {x:X | x∈U ∧ x∈D.tail j ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V)
    (curv : ∀j,∃T C : ℝ,∀x∈U∩D.tail j,T≤D.height x→
      |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C)
    (grad : ∀j,∃T c : ℝ,∀x∈U∩D.tail j,T≤D.height x→F.physicalScalarGradientLength D.height x≤c)
    (carry : ∀j,∃(k : Bool) (l : I) (T : ℝ),∀x∈D.tail j,T≤D.depth j x→
      (if k then ρ else Homeomorph.refl X) x∈U∩D.tail l)
    (p : U) (tail : D.tail i⊆(A.chart p.val).source) (inside : D.tail i⊆U)
    (rad : ∀ᶠ x in D.markedEndFilter i,‖A.chart p.val x‖=Real.exp (D.height x))
    (Rold : ℝ) (outer : ∀y : SpaceModel,Rold≤‖y‖→y∈(A.chart p.val).target ∧
      (A.chart p.val).symm y∈D.tail i ∧ D.depth i ((A.chart p.val).symm y)=Real.log ‖y‖)
    {R₀ : ℝ} (k : OpenPartialHomeomorph Q SpaceModel)
    (view : C.chart (e p)=k ∨ C.chart (e p)=knActualReflectedPhysicalOrbitChart k)
    (target : k.target={y | R₀<‖y‖}) (cofinal : O.productRadius≤R₀)
    (cut : ∀y∈k.target,(O.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H O.a O.a0 O.m O.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H O σ
    let N := fun q=> -met (κ q) (η (κ q)) (O.a⁻¹ • H.T (κ q))
    let u := fun y=>(O.a⁻¹)⁻¹*(O.product.symm (σ (k.symm y))).1-vInf
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    (∀j,∃ c : ℝ,0≤c ∧ ∀ᶠx in D.markedEndFilter j,∀h:x∈U,
      |E'.pairing (D.height∘Subtype.val) ⟨x,h⟩|≤c ∧ |Z'.pairing (D.height∘Subtype.val) ⟨x,h⟩|≤c) →
    (∀q : (ι '' ((univ : Set Ω) ×ˢ Icc (0:ℝ) 2)),
      ∃seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t₀ E' Z' q.val,
        q.val∉U→t₀ q.val=0 ∧ seed.t₀ (A.chart q.val q.val)=t₀ q.val ∧
        (fderiv ℝ (s∘(A.chart q.val).symm) (A.chart q.val q.val))
          (WithLp.toLp 2 (seed.Z₀ (A.chart q.val q.val)))=0) →
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q z,z∈(C.chart q).target→∀a b,C.metric q z a b=C.metric q z b a) →
    (∀q z,z∈(C.chart q).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric q z) x) →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q,∀v:TangentSpace CutModel q,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,0<N q) → (∀q,(G.S q).n=N q) →
    ContDiffOn ℝ ∞ u {x : SpaceModel | SPre<‖x‖} →
    RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀y : SpaceModel,RPre<‖y‖→
      |graphCoreLaplacian u y|≤APre*((1+Real.log ‖y‖)^nPre*‖y‖^(-(7/2):ℝ)) ∧
      ∀a b : Ix3,|actualGraphAxisDerivative b (graphDir (endUnitAxis a) u) y|
        ≤APre*‖y‖^(-(5/2:ℝ)+1/24)) →
    (∀q,defectQuadratic (G.S q)=0) ∧
    (∀q,G₁.K q=0 ∧ E.divergence q=0) ∧
    (∃B≥0,∀q,|R q|≤B) ∧
    ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q) := by
  classical
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro κ met N u E' Z' bounds roomSeeds kf kb gs cf cb cs cp un orth np nr us uj src
  obtain ⟨ic,jet⟩:=the_actual_smooth_reflecting_collar_on_its_original_angular_atlas_pays_its_whole_native_weak_Dirac_band_continuity_and_radial_jet
    A ι W Wo within native fw ang angSource angInv
  choose seeds zeros using roomSeeds
  obtain ⟨Rc,B,Ke,Wf,Λ,Hr,Br,Bp,Kp,Brp,dom,_read,_Ls,plus,seed,_germ,_large,cal,
      metric,fast,radial,shell,rim⟩:=
    the_same_actual_final_harmonic_section_and_its_original_Gauss_fields_give_the_real_growing_Dirac_infinity_inputs_without_separate_end_estimates
      H O mp σ sec C θ G G₁.K η book A F U Uo e p chart gram sm D i tail inside
      (fw p.val) (bw p.val) (hand p.val) (unitHand p.val) (sy p.val) (pos p.val) (marked p.val)
      (compatible D.height D.height_smooth) (grad i) rad Rold outer k view target cofinal cut vInf SPre RPre APre Ap nPre
      (bounds i) kf kb gs cf cb cs cp un orth np nr us uj src
  have w' : Continuous (fun q=>commonDefectWeight (G'.S q)) :=
    (wc.comp e.continuous).congr fun q=>(congrArg commonDefectWeight (same q).1).symm
  have d' : Continuous (fun q=>defectQuadratic (G'.S q)) :=
    (dc.comp e.continuous).congr fun q=>(congrArg defectQuadratic (same q).1).symm
  have pn(q:U):0<(G'.S q).n:=by rw [(same q).1,nr];exact np (e q)
  obtain ⟨po,_conn,far⟩:=
    kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential
      H O σ sec mp
  obtain ⟨q,qpos⟩:=far 0
  have farPos : ∃x:U,0<(G'.S x).p := by
    refine ⟨e.symm q,?_⟩
    rw [(same _).1,pRead,e.apply_symm_apply]
    exact qpos.trans_le (congrFun po q).le
  have smA(p y)(hy:y∈(A.chart p).target):(A.metric p y).transpose=A.metric p y:=
    Matrix.ext fun a b=>sy p y hy b a
  obtain ⟨_,_,zero,shape,spin⟩:=
    D.actual_one_physical_original_ADM_end_and_its_own_measured_half_give_the_original_zero_defect_without_copied_end_prices_or_a_prescribed_spin_sequence
      F partition bw sm smA pos U Uo ρ reflection inv hρ hand unitHand marked t₀ s
      G' G₁' compatible sc ss₀ side anti ori null ι cover fixed V V₀ vol curv grad carry bounds
      ic clock seeds zeros jet p.val i tail inside Λ seed (fun y _=>plus ((A.chart p.val).symm y)) O.sameADMMass mp
      Rc (1/3:ℝ) B Ke (by norm_num) Bp Kp rad dom cal metric fast radial Hr Br Brp w' d' pn endSequence endN farPos shell rim
  obtain ⟨B₀,Bp₀,cap⟩:=the_same_actual_spatial_atlas_and_its_measured_end_exhaustion_pay_one_global_original_scalar_bound_on_the_positive_half
    D A U sm smA pos curv
  have orgZero(q:Q):defectQuadratic (G.S q)=0:=by
    have h:=zero (e.symm q)
    rwa [(same _).1,e.apply_symm_apply] at h
  have div(q:Q):G₁.K q=0 ∧ E.divergence q=0:=by
    have h:=shape (e.symm q)
    change G₁'.K (e.symm q)=0 ∧ E'.divergence (e.symm q)=0 at h
    have flux : E'.divergence (e.symm q)=E.divergence (e (e.symm q)):=rfl
    rwa [(same _).2,flux,e.apply_symm_apply] at h
  have capG(q:Q):|R q|≤B₀:=by
    have hc:=cap (e.symm q)
    rwa [sameScalar,e.apply_symm_apply] at hc
  refine ⟨orgZero,div,⟨B₀,Bp₀,capG⟩,?_⟩
  let AP := A.restrictOpen U Uo
  obtain ⟨fw',inv',th,sh⟩:=
    actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C chart
  intro x
  let u₀:=e.symm x
  obtain ⟨d⟩:=spin u₀
  let c:=d.index
  have xs : e u₀∈(C.chart (e c)).source := by
    have in' : u₀∈(AP.chart c).source := d.contains
    rwa [sh c] at in'
  have ctr : C.chart (e c) (e u₀)=AP.chart c u₀ := (fw' c u₀).symm
  have eq : e u₀=x := e.apply_symm_apply x
  have gg : C.metric (e c)=AP.metric c := (gram c).symm
  have logRead : (fun a=>Real.log ((G.S a).p+(G.S a).n)) ∘ (C.chart (e c)).symm =
      (fun a=>Real.log ((G'.S a).p+(G'.S a).n)) ∘ (AP.chart c).symm := by
    funext y
    change Real.log ((G.S ((C.chart (e c)).symm y)).p+(G.S ((C.chart (e c)).symm y)).n)=
      Real.log ((G'.S ((AP.chart c).symm y)).p+(G'.S ((AP.chart c).symm y)).n)
    rw [(same ((AP.chart c).symm y)).1,inv' c y]
  refine ⟨{
    index := e c
    contains := eq ▸ xs
    domain := d.domain
    open_domain := d.open_domain
    in_target := ?_
    center := ?_
    spin := d.spin
    smooth := d.smooth
    center_positive := ?_
    improved := ?_ }⟩
  · rw [←th c]
    exact d.in_target
  · rw [←eq,ctr]
    exact d.center
  · rw [←eq,ctr]
    exact d.center_positive
  · intro y hy j
    rw [gg,logRead]
    exact d.improved y hy j

#print axioms the_one_real_finite_reflecting_Gauss_double_and_its_original_harmonic_graph_prove_zero_defect_and_return_its_improved_spin_to_the_same_physical_charts
end
end EMClassification.Tod3.C30RSeatFlux

