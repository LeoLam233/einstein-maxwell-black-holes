import C30RSeatSpin.OriginalPhysicalTheActuallySelectedFiniteCrossingChartPaysTheInwardSeedOfItsOwnMeasuredGaussDoubleR3
import C30RSeatSpin.OriginalPhysicalTheOneActualFiniteCrossingAtlasProducesItsRealMeasuredGaussSpinDoubleR2
import C30RSeatSpin.OriginalPhysicalTheActualMeasuredFiniteDiracProofNeedsTheOriginalInwardRowsOnlyOnTheMarkedZeroFacesR2

/-! The original measured Dirac argument uses the true signed charts of
the attached double and their chosen center fields. Only the genuine
marked zero seams need an inward seed. Each such seed is paid by the
writer of the actual metric chart selected at that point. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Matrix Tod4 RestHarmonic RestNewton
  SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance SwitchedFlux SpinWeak SpinCompactness SpatialChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinObstruction
  EMClassification.Tod3.SpinObstruction.C30RSeatSpin EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL

private def c30rTod2OriginalFiniteNormalScaleEquiv (c:ℝ)(cp:c≠0):ℝ≃L[ℝ]ℝ where
  toLinearEquiv:={
    toFun:=fun x=>c*x
    invFun:=fun x=>c⁻¹*x
    left_inv:=by intro x; change c⁻¹*(c*x)=x;rw [←mul_assoc,inv_mul_cancel₀ cp,one_mul]
    right_inv:=by intro x; change c*(c⁻¹*x)=x;rw [←mul_assoc,mul_inv_cancel₀ cp,one_mul]
    map_add':=mul_add c
    map_smul':=by intro b x;change c*(b*x)=b*(c*x);ring}
  continuous_toFun:=continuous_const.mul continuous_id
  continuous_invFun:=continuous_const.mul continuous_id

variable {M S X I J Z:Type*}
  [TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace X][ChartedSpace V X][IsManifold CutModel ∞ X]
  [MeasurableSpace X][BorelSpace X][Nonempty X][SecondCountableTopology X][T2Space X]
  [LocallyCompactSpace X][NormalSpace X][SigmaCompactSpace X][Fintype I][Fintype J]
  [TopologicalSpace Z] {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 15000000 in
theorem c30rTod2_the_same_original_Gauss_and_Spin_book_of_one_uncut_section_pays_its_measured_Dirac_equality_on_its_actual_reflecting_double
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(mp:0<N.sameADMMass)
    (θ:ℝ)(w:Q→ℝ)(Y:J→ Type*)[∀j,TopologicalSpace (Y j)][∀j,Nonempty (Y j)][∀j,CompactSpace (Y j)]
    (ch:∀j,ChartedSpace Ω (Y j))(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U:Set X)(Uo:IsOpen U)(ρ:X≃ₜX)(r:X→ℝ)(pr:X→ Z)(old:Q→ Z)(V₀:J→ Set Z)
    (B:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U Uo ρ r pr old V₀) [Nonempty U]
    (C:ActualSpatialMetricAtlas Q)(P:RestActualNativeSection C H.outside) {t R:Q→ℝ}
    {E₀ Z₀:RestActualSpatialDivergenceField C}(G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z₀)
    (G₁:ActualHorizontalPairedFirstGeometry G)(η:(q:M)→ TVec q)
    (A:ActualSpatialMetricAtlas X)(F:ActualC30RMarkedSpinLift A)(part:ActualSpinBorelPartition A)
    (chart:∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo B.π C p)
    (gram:∀p:U,A.metric p.val=C.metric (B.π p))
    (sm:∀q s,ContDiffOn ℝ ∞ (A.transition q s) (A.spinOverlap q s))
    (fw:∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source)
    (bw:∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sym:∀p z,z∈(A.chart p).target→∀i j,A.metric p z i j=A.metric p z j i)
    (pos:∀p z,z∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v)
    (hand:X→ℝ)(uHand:∀x,hand x=1∨hand x= -1)(mHand:∀p:U,hand p.val=G.sigma (B.π p))
    (mark:∀p z,z∈(A.chart p).target→ F.coframe p z=actualPhysicalOrientedSpinCoframe (hand p) (A.metric p z))
    (good:∀φ:X→ℝ,ContMDiff CutModel RModel ∞ φ → restActualSpatialWrittenSmooth A φ)
    (ref:ActualNativeSpatialIsometry A ρ)(inv:∀x,ρ (ρ x)=x)
    (seam:∀x,x∉U→ρ x∉U→∃j,x∈(B.K j).chart.source ∧ A.chart x=(B.K j).chart ∧ A.metric x=(B.K j).gram)
    (roomSmooth:∀j,ContMDiffOn CutModel NativeSpaceModel ∞ (B.K j).chart (B.K j).chart.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (B.K j).chart.symm (B.K j).chart.target)
    (rcont:Continuous r)(side:U={x|0<r x})(flip:∀x,r (ρ x)= -r x)(fixed:∀x,r x=0→ρ x=x)
    (oldR:∀x,pr (ρ x)=pr x)(endDisj:Pairwise (fun i j=>Disjoint (V₀ i) (V₀ j)))
    (angF:letI:=ch; ∀i (p:Y i),ContMDiffOn PC PC ∞ (chartAt Ω p) (chartAt Ω p).source)
    (angB:letI:=ch; ∀i (p:Y i),ContMDiffOn PC PC ∞ (chartAt Ω p).symm (chartAt Ω p).target)
    (pre:IsPreconnected U)(null:A.volume {x:X|r x=0}=0)
    (D:ActualSpinEndHeightCover X I)(i:I)(even:∀x,D.height (ρ x)=D.height x)
    (p:U)(tail:D.tail i⊆(A.chart p.val).source)(inside:D.tail i⊆U)
    (rad:∀ᶠ x in D.markedEndFilter i,‖A.chart p.val x‖=Real.exp (D.height x))
    (Rold:ℝ)(outer:∀z:V,Rold≤‖z‖→ z∈(A.chart p.val).target ∧
      (A.chart p.val).symm z∈D.tail i ∧ D.depth i ((A.chart p.val).symm z)=Real.log ‖z‖)
    {r₀:ℝ}(k:OpenPartialHomeomorph Q V)
    (view:C.chart (B.π p)=k∨C.chart (B.π p)=knActualReflectedPhysicalOrbitChart k)
    (target:k.target={z:V|r₀<‖z‖})(cofinal:N.productRadius≤r₀)
    (cut:∀z∈k.target,(N.product (0,k.symm z)).val=
      restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ z))
    (vInf SPre RPre APre:ℝ)(Ap:0≤APre)(nPre:ℕ):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    letI:∀j,ChartedSpace Ω (Y j):=ch
    let σ:Q→ H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→ M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let N₀:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    let forms:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ
    let β:MetricField M:=fun m=>(forms m).2
    let Ω₀:MetricField M:=fun m=>(forms m).1
    let b:((m:M)→ TVec m→L[ℝ]ℝ):=fun m=>met m (N.a⁻¹ • H.T m)
    let E':=actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf B.π C chart gram E₀
    let Z':=actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf B.π C chart gram Z₀
    let t₀:=actualSpinThresholdFromItsOneOriginalGaussBook B.π t
    let Scal:=fun x=>actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
    let u:=fun z=>(N.a⁻¹)⁻¹*(N.product.symm (σ (k.symm z))).1-vInf
    ∀(G':ActualUnreflectedPhysicalPairedGeometry (t₀∘Subtype.val) (Scal∘Subtype.val) E' Z')
      (G₁':ActualHorizontalPairedFirstGeometry G')
      (same:∀q:U,G'.S q=G.S (B.π q) ∧ G₁'.K q=G₁.K (B.π q))
      (sameScalar:∀q:U,Scal q.val=R (B.π q))
      (wc:Continuous (fun q=>commonDefectWeight (G.S q))) (dc:Continuous (fun q=>defectQuadratic (G.S q)))
      (endSequence:ℕ→ U) (endN:Tendsto (fun n=>(G'.S (endSequence n)).n) atTop (𝓝 0))
      (Vmax:ℝ)(Vpos:0≤Vmax),
    (∀(j:I)(n:ℕ),2≤n→ A.volume {x:X|x∈U ∧ x∈D.tail j ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal Vmax) →
    (∀j,∃T C:ℝ,∀x∈U∩D.tail j,T≤D.height x→|actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C) →
    (∀j,∃T c:ℝ,∀x∈U∩D.tail j,T≤D.height x→ F.physicalScalarGradientLength D.height x≤c) →
    (∀j,∃(k:Bool)(l:I)(T:ℝ),∀x∈D.tail j,T≤D.depth j x→(if k then ρ else Homeomorph.refl X) x∈U∩D.tail l) →
    (∀j,∃c:ℝ,0≤c ∧ ∀ᶠx in D.markedEndFilter j,∀h:x∈U,
      |E'.pairing (D.height∘Subtype.val) ⟨x,h⟩|≤c ∧ |Z'.pairing (D.height∘Subtype.val) ⟨x,h⟩|≤c) →
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ → P.lift=κ →
    (∀q,t q=(G.S q).t) →
    (∀q,(G.S q).p=knActualPhysicalOriginalRadialPotential H N q) →
    (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H N σ C θ q (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    (∀q z,z∈(C.chart q).target→∀i j,C.metric q z i j=C.metric q z j i) →
    (∀q z,z∈(C.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (C.metric q z) v) →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q v,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,0<N₀ q) → (∀q,(G.S q).n=N₀ q) →
    (∀q,(G.S q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re) →
    (∀q i,E₀.vector q (C.chart q q) i=G.sigma q*
      restActualSpatialCyclicDensity (P.nativeForm β q (C.chart q q)) i/actualHorizontalChartDensity (C.metric q) (C.chart q q)) →
    Z₀.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω₀ b →
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ u {z:V|SPre<‖z‖} → RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀z:V,RPre<‖z‖→|graphCoreLaplacian u z|≤APre*((1+Real.log ‖z‖)^nPre*‖z‖^(-(7/2):ℝ)) ∧
      ∀i j:Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) z|≤APre*‖z‖^(-(5/2:ℝ)+1/24)) →
    (∀q,defectQuadratic (G.S q)=0) ∧
    (∀q,G₁.K q=0 ∧ E₀.divergence q=0) ∧
    (∃B≥0,∀q,|R q|≤B) ∧
    ∀q,Nonempty (ActualLocalImprovedLimitAtPoint C (fun x=>Real.log ((G.S x).p+(G.S x).n)) q):=by
  classical
  subst U
  let U:Set X:={x|0<r x}
  have side:U={x|0<r x}:=rfl
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:∀j,ChartedSpace Ω (Y j):=ch
  letI:Nonempty U:=B.positivePoints
  intro σ κ met N₀ forms β Ω₀ b E' Z' t₀ Scal u G' G₁' same sScal wc dc endSequence endN Vmax Vpos vol curv grad carry bounds
    sec ss pl slotT pRead book cf cb cs cp unit orth positive nr potential electric rotation kf kb us uj estimates
  have nullSeam:A.volume {x:X|x∉U ∧ ρ x∉U}=0:=by
    have eq:{x:X|x∉U ∧ ρ x∉U}={x:X|r x=0}:=by
      ext x
      rw [side]
      change (¬0<r x ∧ ¬0<r (ρ x))↔r x=0
      rw [flip]
      constructor
      · rintro ⟨h,k⟩
        exact le_antisymm (le_of_not_gt h) (neg_nonpos.mp (le_of_not_gt k))
      · intro h
        simp [h]
    rw [eq]
    exact null
  have writer(j:J)(y:Y j)(q:ℝ)(hq:q∈Ioo (-(1/2:ℝ)) (1/2)):
    ∃(V₁:Set (Y j×ℝ))(K:OpenPartialHomeomorph X V)(a₀:OpenPartialHomeomorph (Y j) Ω)(L:(ℝ×Ω)≃L[ℝ]V),
      IsOpen V₁ ∧ (y,q)∈V₁ ∧
      ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ K K.source ∧
      ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ K.symm K.target ∧
      ContMDiffOn PC PC ∞ a₀ a₀.source ∧
      ∀z∈V₁,∃ hz:z.2∈Ioo (-(1/2:ℝ)) (1/2),z.1∈a₀.source ∧
        L (z.2,a₀ z.1)∈K.target ∧ ((B.J j).symm (z.1,⟨z.2,hz⟩)).val=K.symm (L (z.2,a₀ z.1)):=by
    obtain ⟨m,mem,hit⟩:=T.covers j y
    let ix:Σ i,↥(T.marks i):=⟨j,⟨m,mem⟩⟩
    let a₀:=B.angle ix
    let K:=(B.K ix).chart
    obtain ⟨src,_,af,_,Ks,Kt,_,Kread,_,_,_,_,_,_,_,_,_,_⟩:=B.actual ix
    have ap:0<2*T.a j:=mul_pos (by norm_num) (T.ap j)
    let L:=((c30rTod2OriginalFiniteNormalScaleEquiv (2*T.a j) ap.ne').prodCongr
      (ContinuousLinearEquiv.refl ℝ Ω)).trans originalCylinderAxisCL.symm
    let V₁:=a₀.source×ˢIoo (-(1/2:ℝ)) (1/2)
    refine ⟨V₁,K,a₀,L,a₀.open_source.prod isOpen_Ioo,⟨src.symm ▸ hit,hq⟩,(roomSmooth ix).1,(roomSmooth ix).2,af,?_⟩
    intro z hz
    let x: B.rooms j := (B.J j).symm (z.1,⟨z.2,hz.2⟩)
    have xx:B.J j x=(z.1,⟨z.2,hz.2⟩):=(B.J j).apply_symm_apply _
    have xk:x.val∈K.source:=(Ks _).mpr ⟨x.property,by rw [xx];exact hz.1⟩
    have eq:K x.val=L (z.2,a₀ z.1):=by
      apply originalCylinderAxisCL.injective
      have e₁:=Kread x
      rw [xx] at e₁
      change ax (K x.val)=ax (originalCylinderAxisCL.symm (2*T.a j*z.2,a₀ z.1))
      rw [originalCylinderAxisCL.apply_symm_apply]
      exact e₁
    exact ⟨hz.2,hz.1,eq ▸ K.map_source xk,eq ▸ (K.left_inv xk).symm⟩
  obtain ⟨Dface,ι,faces,time,_,_,_,_,close⟩:=
    the_actual_measured_finite_Dirac_equality_only_needs_the_original_inward_rows_on_each_unchanged_marked_zero_face
      N mp σ sec C θ G G₁ η book pRead A F part U Uo B.π chart gram sm fw bw sym pos hand uHand
      mark good ρ ref inv D i even t₀ G' G₁' same sScal wc dc r rcont side flip fixed
      pr oldR V₀ endDisj Y B.rooms B.roomOpen B.roomDisjoint B.J B.radial B.roomMark B.roomCover angF angB
      writer pre nullSeam endSequence endN Vmax Vpos vol curv grad carry p tail inside rad Rold outer k view target cofinal cut vInf SPre RPre APre Ap nPre
  apply close.2 bounds ?_ kf kb ss cf cb cs cp unit orth positive nr us uj estimates
  intro j y
  let q₀:J:=j
  let p₀: B.rooms j :=(B.J j).symm (y,⟨0,by norm_num⟩)
  let x:X:=p₀.val
  have zeroR:r x=0:= (B.radial j p₀).symm.trans (congrArg (fun p:Y j×Ioo (-(1/2:ℝ)) (1/2)=>p.2.val) ((B.J j).apply_symm_apply _))
  have nx:x∉U:=by rw [side];change ¬0<r x;rw [zeroR];exact lt_irrefl 0
  have nrx:ρ x∉U:=by rw [side];change ¬0<r (ρ x);rw [flip,zeroR,neg_zero];exact lt_irrefl 0
  obtain ⟨m,mx,cm,gm⟩:=seam x nx nrx
  let K := B.K m
  obtain ⟨_,_,_,_,Ks,_,_,Kr,_,_,_,_,_,_,_,_,_,_⟩:=B.actual m
  have rCoord(z:X)(hz:z∈K.chart.source):(K.chart z) 0=2*T.a m.1*r z:=by
    obtain ⟨t,_⟩:=(Ks z).mp hz
    have e:=congrArg Prod.fst (Kr ⟨z,t⟩)
    change K.chart z 0=2*T.a m.1*(B.J m.1 ⟨z,t⟩).2.val at e
    rw [B.radial] at e
    exact e
  have zx:A.chart x x 0=0:=by
    rw [cm,rCoord x mx,zeroR,mul_zero]
  let d₁:=4/T.a m.1
  have dp:0<d₁:=div_pos (by norm_num) (T.ap m.1)
  have written(z:V)(hz:z∈(A.chart x).target):
      (A.chart x).symm z∈Dface.O m.1 ∧ Dface.t m.1 ((A.chart x).symm z)=d₁*z 0:=by
    rw [cm] at hz ⊢
    let y:=K.chart.symm z
    have yp:y∈K.chart.source:=K.chart.map_target hz
    have kr:r y*(2*T.a m.1)=z 0:=by
      rw [mul_comm,←rCoord y yp,K.chart.right_inv hz]
    refine ⟨faces.symm ▸ ((Ks y).mp yp).choose,?_⟩
    rw [time]
    change 8*r y=(4/T.a m.1)*z 0
    rw [←kr]
    field_simp [(T.ap m.1).ne']
    <;> ring
  exact c30rTod2_the_original_chart_chosen_on_the_finite_seam_pays_its_actual_inward_seed_and_zero_flux_from_the_same_uncut_Gauss_Fields
    N Qe θ w (ch m.1) (T.reg m.1) (T.c m.1) (T.a m.1) m.2.val (T.writers m.1 m.2.val)
    Dface B.π ρ (B.rooms m.1) (B.J m.1) (B.angle m) K (B.actual m)
    A C P x m.1 d₁ dp cm gm zx written chart gram t G.sigma G.S slotT hand mHand E₀ Z₀ F uHand mark sym pos η
    pl sec ss unit orth (fun q=>⟨nr q,potential q,positive q⟩) cf cb electric rotation

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_original_Gauss_and_Spin_book_of_one_uncut_section_pays_its_measured_Dirac_equality_on_its_actual_reflecting_double
