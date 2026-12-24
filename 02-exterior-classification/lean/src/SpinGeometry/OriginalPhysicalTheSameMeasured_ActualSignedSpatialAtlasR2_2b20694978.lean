import C30RSeatSpin.OriginalPhysicalTheSameFiniteReflectingGaussDoubleUsesItsOwnFinalHarmonicGraphToPayTheOriginalDiracEqualityR3
import C30RSeatSpin.OriginalPhysicalTheOneSignedPhysicalRoomAtlasProducesItsEntireFiniteMeasuredDiracBandAndTheSameActualAngularCharts

/-! The original measured finite Dirac equality now generates its entire
inward test band from the same true signed spatial atlas. The radius,
angular label, cutoff, physical orientation, and harmonic ADM graph
are from the same geometry. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Matrix Tod4 RestHarmonic RestNewton
  SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance SwitchedFlux SpinWeak SpinCompactness SpatialChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 20000000

variable {M S X I B P Y : Type*}
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace X] [ChartedSpace SpaceModel X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X] [SecondCountableTopology X]
  [IsManifold CutModel ∞ X] [T2Space X] [LocallyCompactSpace X] [NormalSpace X] [SigmaCompactSpace X]
  [Fintype B] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_actual_finite_Gauss_double_uses_its_original_signed_atlas_to_supply_the_whole_measured_Dirac_band_and_the_zero_defect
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
    (t₀ : X→ℝ)
    (G' : ActualUnreflectedPhysicalPairedGeometry (t₀∘Subtype.val) (actualSpatialAtlasScalarCurvature A∘Subtype.val)
      (actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E)
      (actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z))
    (G₁' : ActualHorizontalPairedFirstGeometry G')
    (same : ∀q : U,G'.S q=G.S (e q) ∧ G₁'.K q=G₁.K (e q))
    (sameScalar : ∀q : U,actualSpatialAtlasScalarCurvature A q.val=R (e q))
    (wc : Continuous (fun q=>commonDefectWeight (G.S q))) (dc : Continuous (fun q=>defectQuadratic (G.S q)))
    (s₀ : X→ℝ) (sc₀ : Continuous s₀) (baseSide : U={x|0<s₀ x})
    (flip₀ : ∀x,s₀ (ρ x)= -s₀ x) (fix₀ : ∀x,s₀ x=0→ρ x=x)
    (oldProj : X→P) (oldProjρ : ∀x,oldProj (ρ x)=oldProj x)
    (oldMark : B→Set P) (oldDisj : Pairwise fun i j=>Disjoint (oldMark i) (oldMark j))
    (Y₀ : B→Type*) [∀i,TopologicalSpace (Y₀ i)] [∀i,Nonempty (Y₀ i)]
    [∀i,CompactSpace (Y₀ i)] [∀i,ChartedSpace Y (Y₀ i)]
    (oldRooms : B→Set X) (openRooms : ∀i,IsOpen (oldRooms i))
    (roomDisj : Pairwise fun i j=>Disjoint (oldRooms i) (oldRooms j))
    (J : ∀i,oldRooms i≃ₜY₀ i×Ioo (-(1/2:ℝ)) (1/2))
    (roomRead : ∀i x,(J i x).2.val=s₀ x.val)
    (physicalMark : ∀i x,x∈oldRooms i→ oldProj x∈oldMark i)
    (coverRooms : ∀x,s₀ x∈Ioo (-(1/2:ℝ)) (1/2)→∃i,x∈oldRooms i)
    (angleF : ∀i (p : Y₀ i),ContMDiffOn (𝓘(ℝ,Y)) (𝓘(ℝ,Y)) ∞ (chartAt Y p) (chartAt Y p).source)
    (angleB : ∀i (p : Y₀ i),ContMDiffOn (𝓘(ℝ,Y)) (𝓘(ℝ,Y)) ∞ (chartAt Y p).symm (chartAt Y p).target)
    (physical : ∀i (p : Y₀ i) r,r∈Ioo (-(1/2:ℝ)) (1/2) →
      ∃ (V : Set (Y₀ i×ℝ)) (Kroom : OpenPartialHomeomorph X SpaceModel)
        (a : OpenPartialHomeomorph (Y₀ i) Y) (L : (ℝ×Y)≃L[ℝ] SpaceModel),
        IsOpen V ∧ (p,r)∈V ∧
        ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ Kroom Kroom.source ∧
        ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ Kroom.symm Kroom.target ∧
        ContMDiffOn (𝓘(ℝ,Y)) (𝓘(ℝ,Y)) ∞ a a.source ∧
        ∀ z∈V,∃ hz : z.2∈Ioo (-(1/2:ℝ)) (1/2),z.1∈a.source ∧
          L (z.2,a z.1)∈Kroom.target ∧
          ((J i).symm (z.1,⟨z.2,hz⟩)).val=Kroom.symm (L (z.2,a z.1)))
    (ori : IsPreconnected U) (nullSeam : A.volume {x:X | x∉U ∧ ρ x∉U}=0)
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
    (Rold : ℝ) (outer : ∀y : SpaceModel,Rold≤‖y‖→ y∈(A.chart p.val).target ∧
      (A.chart p.val).symm y∈D.tail i ∧ D.depth i ((A.chart p.val).symm y)=Real.log ‖y‖)
    {R₀ : ℝ} (k : OpenPartialHomeomorph Q SpaceModel)
    (view : C.chart (e p)=k ∨ C.chart (e p)=knActualReflectedPhysicalOrbitChart k)
    (target : k.target={y | R₀<‖y‖}) (cofinal : O.productRadius≤R₀)
    (cut : ∀y∈k.target,(O.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H O.a O.a0 O.m O.A.inverseChart (restTimeWrittenSlice τ y))
    (vInf SPre RPre APre : ℝ) (Ap : 0≤APre) (nPre : ℕ) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let Ω := Σ i,Y₀ i
    letI : ChartedSpace Y Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=Y₀) (E:=Y)
    let κ := fun q=>(σ q).val
    let met := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H O σ
    let N := fun q=> -met (κ q) (η (κ q)) (O.a⁻¹ • H.T (κ q))
    let u := fun y=>(O.a⁻¹)⁻¹*(O.product.symm (σ (k.symm y))).1-vInf
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    ∃ (finite : ActualPhysicalSphericalSeamNormalCover X B {x|0<s₀ x}) (ι : Ω×ℝ→X),
    let s := finite.signed
    finite.O=oldRooms ∧ (∀i x,finite.t i x=8*s₀ x) ∧
    ContMDiff CutModel RModel ∞ s ∧ U={x|0<s x} ∧ (∀x,s (ρ x)= -s x) ∧
    ContMDiffOn ((𝓘(ℝ,Y)).prod RModel) CutModel ∞ ι ((univ : Set Ω)×ˢIoo (-(4:ℝ)) 4) ∧
    (∀i (y : Y₀ i) r,r∈Icc (0:ℝ) 2 →
      ∃ hr : ((1/2:ℝ)/4)*r∈Ioo (-(1/2:ℝ)) (1/2),
        ι (⟨i,y⟩,r)=((J i).symm (y,⟨((1/2:ℝ)/4)*r,hr⟩)).val) ∧
    ((∀j,∃ c : ℝ,0≤c ∧ ∀ᶠx in D.markedEndFilter j,∀h:x∈U,
      |E'.pairing (D.height∘Subtype.val) ⟨x,h⟩|≤c ∧ |Z'.pairing (D.height∘Subtype.val) ⟨x,h⟩|≤c) →
    (∀q : (ι '' ((univ : Set Ω) ×ˢ Icc (0:ℝ) 2)),
      ∃seed : ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t₀ E' Z' q.val,
        q.val∉U→ t₀ q.val=0 ∧ seed.t₀ (A.chart q.val q.val)=t₀ q.val ∧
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
    ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q)) := by
  classical
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let Ω := Σi,Y₀ i
  letI : ChartedSpace Y Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=Y₀) (E:=Y)
  obtain ⟨fin,ι,choices,scale,ss,side,odd,zero,wo,wi,native,cover,fixed,clock,compact,angInv,points⟩ :=
    the_one_actual_signed_physical_room_atlas_builds_its_own_smooth_global_cutoff_and_entire_finite_Dirac_band_in_the_same_native_angular_charts
      s₀ sc₀ ρ inv flip₀ fix₀ oldProj oldProjρ oldMark oldDisj oldRooms openRooms roomDisj
      J roomRead physicalMark coverRooms angleF angleB physical
  letI : CompactSpace Ω := ⟨compact⟩
  have st : U={x|0<fin.signed x} := baseSide.trans side
  have nul : A.volume {x:X|fin.signed x=0}=0 := by
    have equal : {x:X|fin.signed x=0}={x:X|x∉U ∧ ρ x∉U} := by
      ext x
      change fin.signed x=0 ↔ x∉U ∧ ρ x∉U
      simpa only [baseSide] using zero x
    rw [equal]
    exact nullSeam
  refine ⟨fin,ι,choices,scale,ss,st,odd,native,points,?_⟩
  exact the_one_real_finite_reflecting_Gauss_double_and_its_original_harmonic_graph_prove_zero_defect_and_return_its_improved_spin_to_the_same_physical_charts
    (Ω:=Ω) (Y:=Y) O mp σ sec C θ G G₁ η book pRead A F partition U Uo e chart gram sm fw bw sy pos hand unitHand marked
    compatible ρ reflection inv D i hρ t₀ fin.signed G' G₁' same sameScalar wc dc
    ss.continuous (compatible _ ss) st odd ori nul
    ι ((univ : Set Ω)×ˢIoo (-(4:ℝ)) 4) wo wi native (chartAt Y) (mem_chart_source Y) angInv
    (fun x hx h=>cover x (baseSide ▸ hx) h) fixed clock endSequence endN V V₀ vol curv grad carry
    p tail inside rad Rold outer k view target cofinal cut vInf SPre RPre APre Ap nPre

#print axioms the_same_actual_finite_Gauss_double_uses_its_original_signed_atlas_to_supply_the_whole_measured_Dirac_band_and_the_zero_defect
end
end EMClassification.Tod3.C30RSeatFlux
