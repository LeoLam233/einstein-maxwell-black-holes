import C30RSeatSpin.OriginalPhysicalTheSameADMHeightAndTwoFieldsSupplyOneGlobalAmplitudeAndEveryGrowingDiracInfinityInputR2
import _native_ldh_flux_15.C30RSeatFluxTheOneFinalPhysicalGraphPaysAllNativeOuterDiracInputs

/-! Put the final graph's genuine harmonic equation and two height jets
directly into the actual doubled Dirac infinity theorem. The harmonic
Hodge hand, proper positive amplitude, weighted conformal derivative,
radial electric inequality, and original switched-current cancellation
come from that one physical graph and its original Gauss book. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 RestHarmonic RestNewton
open SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance SwitchedFlux
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S X I : Type*}
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace X] [ChartedSpace SpaceModel X] [Fintype I]

set_option maxHeartbeats 21000000 in
theorem the_same_actual_final_harmonic_section_and_its_original_Gauss_fields_give_the_real_growing_Dirac_infinity_inputs_without_separate_end_estimates
    (H : ClassificationInput (M:=M) (S:=S)) {τ : ℝ} (O : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<O.sameADMMass) (σ : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (sec : ∀q,H.actualOrbitProjection (σ q)=q)
    (C : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (θ : ℝ) {t R : OrbitSpace H.flow H.outside→ℝ}
    {E Z : RestActualSpatialDivergenceField C} (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K : OrbitSpace H.flow H.outside→M3) (η : (q : M)→TVec q)
    (book : ∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H O σ C θ q (G.S q)
      (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    (A : ActualSpatialMetricAtlas X) (F : ActualC30RMarkedSpinLift A)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ OrbitSpace H.flow H.outside) (p : U)
    (chart : ∀q : U,A.chart q.val=actualSpinOriginalChartInThePositiveHalf U Uo e C q)
    (gram : ∀q : U,A.metric q.val=C.metric (e q))
    (smooth : ∀q r,ContDiffOn ℝ ∞ (A.transition q r) (A.spinOverlap q r))
    (D : ActualSpinEndHeightCover X I) (i : I)
    (tail : D.tail i⊆(A.chart p.val).source) (inside : D.tail i⊆U)
    (forward : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p.val) (A.chart p.val).source)
    (backward : ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p.val).symm (A.chart p.val).target)
    (hand : ℝ) (unitHand : hand=1 ∨ hand= -1)
    (sy : ∀y∈(A.chart p.val).target,∀a b,A.metric p.val y a b=A.metric p.val y b a)
    (pos : ∀y∈(A.chart p.val).target,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p.val y) v)
    (marked : ∀y∈(A.chart p.val).target,
      F.coframe p.val y=actualPhysicalOrientedSpinCoframe hand (A.metric p.val y))
    (written : restActualSpatialWrittenSmooth A D.height)
    (grad : ∃T B : ℝ,∀x∈U∩D.tail i,T≤D.height x→F.physicalScalarGradientLength D.height x≤B)
    (rad : ∀ᶠ x in D.markedEndFilter i,‖A.chart p.val x‖=Real.exp (D.height x))
    (Rold : ℝ) (outer : ∀y : SpaceModel,Rold≤‖y‖→y∈(A.chart p.val).target ∧
      (A.chart p.val).symm y∈D.tail i ∧ D.depth i ((A.chart p.val).symm y)=Real.log ‖y‖)
    {R₀ : ℝ} (k : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (view : C.chart (e p)=k ∨ C.chart (e p)=knActualReflectedPhysicalOrbitChart k)
    (target : k.target={y | R₀<‖y‖}) (cofinal : O.productRadius≤R₀)
    (cut : ∀y∈k.target,(O.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H O.a O.a0 O.m O.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H O σ
    let N := fun q=> -met (κ q) (η (κ q)) (O.a⁻¹ • H.T (κ q))
    let u := fun y=>(O.a⁻¹)⁻¹*(O.product.symm (σ (k.symm y))).1-vInf
    let c := A.chart p.val
    let h := A.metric p.val
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E' (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z' (fun _=>0)
    (∃C : ℝ,0≤C ∧ ∀ᶠ x in D.markedEndFilter i,∀hx:x∈U,
      |E'.pairing (D.height ∘ Subtype.val) ⟨x,hx⟩|≤C ∧
      |Z'.pairing (D.height ∘ Subtype.val) ⟨x,hx⟩|≤C) →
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
    ∃ (Rc C₀ Ke : ℝ) (W : SpaceModel≃L[ℝ]SpaceModel) (Λ : X→ℝ) (Hᵣ Bᵣ : ℝ),
      let L := trueOuterErnstLapse H τ O ∘ W
      let l := Λ ∘ c.symm
      let d := fun x=>actualNativeFrameD h (D.height ∘ c.symm) (c x)
      let a := fun x=>dot (d x) (actualNativeFrameD h l (c x))
      0≤C₀ ∧ 0≤Ke ∧ 0≤Bᵣ ∧
      (∀y : SpaceModel,Rc≤‖y‖→y∈c.target ∧ c.symm y∈D.tail i ∧ D.depth i (c.symm y)=Real.log ‖y‖) ∧
      (∀q∈k.source,C.chart (e p) q=W (k q)) ∧
      ContMDiff CutModel RModel ∞ Λ ∧ (∀x,0<Λ x) ∧ ContDiffOn ℝ ∞ l c.target ∧
      (∀ᶠ x in D.markedEndFilter i,l=ᶠ[𝓝 (c x)] L) ∧ Tendsto Λ (D.markedEndFilter i) atTop ∧
      (∀y : ℝ→SpaceModel,(∀ᶠ r in atTop,‖y r‖=r)→
        Tendsto (fun r=>Λ (c.symm (y r))/r) atTop (𝓝 O.sameADMMass⁻¹)) ∧
      Tendsto (fun x a b=>nativeSpinConformalMetric h l (c x) a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots) ∧
      (∀ᶠx in D.markedEndFilter i,(Λ x)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric h l) (c x)
        ≤C₀*Real.exp (-(1/3:ℝ)*D.height x)) ∧
      (∀y : SpaceModel,Rc≤‖y‖→
        |actualNativeElectricCoefficient h
          (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E' Z' p.val) y y/2-1|
          ≤Ke*((1+Real.log ‖y‖)/‖y‖)) ∧
      (∀ᶠx in D.markedEndFilter i,|a x/Λ x|≤Hᵣ ∧ dot (d x) (d x)≤Bᵣ^2) ∧
      Tendsto (fun x=>Λ x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x-
        actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro Q κ met N u c h E' Z' E₀ Z₀ bounds kf kb gs cf cb cs cp unit orth np nslot us uj src
  obtain ⟨W,ε,es,cols,normW,read,⟨R₁,R₁o,Ke,Kep,price⟩,⟨near,B,Bp,jet⟩,err,_⟩ :=
    actual_the_one_final_primitive_and_original_Maxwell_book_pay_all_infinity_prices_for_its_native_growing_spinor
      H O mp σ sec C (e p) θ G K η book k view target cofinal cut vInf SPre RPre APre Ap nPre
        kf kb gs cf cb cs cp unit orth np nslot us uj src
  let R := max Rold R₁
  have dom (y : SpaceModel) (hy : R≤‖y‖) :
      y∈c.target ∧ c.symm y∈D.tail i ∧ D.depth i (c.symm y)=Real.log ‖y‖ :=
    outer y ((le_max_left _ _).trans hy)
  have val (y : SpaceModel) (hy : R≤‖y‖) :
      y∈(C.chart (e p)).target ∧
      |actualNativeElectricCoefficient (C.metric (e p)) (actualPhysicalTransportNativeEPlus E Z (e p)) y y/2-1|
        ≤Ke*((1+Real.log ‖y‖)/‖y‖) :=
    let b := price y ((le_max_right _ _).trans hy)
    ⟨b.1,b.2.2⟩
  have rem :
      Tendsto (fun y=>(trueOuterErnstLapse H τ O ∘ W) y • actualPhysicalTransportNativeEPlus E Z (e p) y-
        actualNativeFrameD (C.metric (e p)) (trueOuterErnstLapse H τ O ∘ W) y)
        (Filter.comap (fun y : SpaceModel=>‖y‖) atTop) (𝓝 0) := by
    simpa only [actualPhysicalTransportNativeEPlus,actualPhysicalTransportEPlusVector] using err 1 (by norm_num)
  obtain ⟨Λ,Hr,Br,reg,pΛ,chartΛ,ger,large,lc,metric,opt,radial,Brp,shell,rim⟩ :=
    the_one_original_physical_ADM_book_produces_its_actual_global_positive_amplitude_and_all_matched_growing_Dirac_rim_inputs
      H τ O mp A C F U Uo e chart gram smooth E Z p D i tail inside forward backward
        hand unitHand sy pos marked written grad W normW rad R (1/3:ℝ) B Ke dom bounds near jet val rem
  exact ⟨R,B,Ke,W,Λ,Hr,Br,Bp,Kep,Brp,dom,read,reg,pΛ,chartΛ,ger,large,lc,metric,opt,radial,shell,rim⟩

#print axioms the_same_actual_final_harmonic_section_and_its_original_Gauss_fields_give_the_real_growing_Dirac_infinity_inputs_without_separate_end_estimates
end
end EMClassification.Tod3.C30RSeatFlux
