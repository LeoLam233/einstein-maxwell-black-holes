import C30RSeatSpin.OriginalPhysicalTheOneMeasuredGaussSpinDoubleWithItsActualFiniteCrossingsPaysTheOriginalDiracEqualityR4
import C30RSeatSpin.OriginalPhysicalTheSameAttachedFiniteCapsKeepTheCompactCoreOfItsActualUnboundedEndsR3
import C30RSeatSpin.OriginalPhysicalTheOneActualFiniteAttachmentHasItsOwnCountableAmbientTopologyAndCompactZeroFace
import C30RSeatSpin.OriginalPhysicalTheSameDeepLogarithmicCollarKeepsItsActualFiveDiracPricesAndItsNativeSmoothDepthR2
import C30RSeatSpin.OriginalPhysicalTheActuallyFilledDoubleKeepsItsOriginalHarmonicADMChartAndBothExactGrowingDiracRadiusRows

/-! Fill the genuine finite caps, keep only the remaining original
unbounded ends, and use the measured fields of that same Gauss book.
There is no assumed doubled Dirac exhaustion or assumed Dirac equality. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Topology TopologicalSpace Matrix MeasureTheory
  Tod4 SpinEnd SpinClifford RestHarmonic RestNewton Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry SpinWeak SwitchedFlux
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin
  Tod3.SpinEnd.C30RSeatSpin EMClassification.C30RSeatEnds EMClassification.PairedFlux
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
universe uY
variable {M S I J:Type*}
  [TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 15500000 in
theorem c30rTod2_the_same_actual_finite_attachment_and_all_its_remaining_original_logarithmic_ends_pay_the_full_measured_dirac_equality
    [Fintype I][Fintype J][T2Space Q][PreconnectedSpace Q][Nonempty Q][SecondCountableTopology Q]
    [MeasurableSpace Q][BorelSpace Q]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (one:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)(mp:0<N.sameADMMass)
    (θ:ℝ)(w:Q→ℝ)(gap:∀x∈H.outside,c30rOriginalF H x<1)
    (Y:J → Type uY)(Z:I → Type uY)
    [∀j,TopologicalSpace (Y j)][∀j,T2Space (Y j)][∀j,CompactSpace (Y j)][∀j,Nonempty (Y j)]
    [∀i,TopologicalSpace (Z i)][∀i,CompactSpace (Z i)]
    (ch:∀j,ChartedSpace Ω (Y j))(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (angle:∀j,Y j≃ₜActualEndUnitSphere)
    (cycles:∀j (z:NativeChain (Y j) 1),nativeDel1 (Y j) z=0→∃v:NativeChain (Y j) 2,nativeDel2 (Y j) v=z)
    (Cu:∀i,ActualTopologicalProductCollar Q (Z i))(d:I⊕J→ℝ)
    (late:∀j,(T.W j).lower<d (.inr j))(deep:∀i,(Cu i).lower<d (.inl i))
    (dp:∀i,0≤d (.inl i))
    (allSep:let A:=c30rTod2TheSameRegularAugmentedRimCollars Z Y Cu T.W;
      Pairwise (fun i j=>Disjoint ((A i).U:Set Q) ((A j).U:Set Q)))
    (core:IsCompact (originalDistinctAngularEndCut (c30rTod2TheSameRegularAugmentedRimCollars Z Y Cu T.W)
      d (Finset.univ:Finset (I⊕J))))
    (B:ActualSpatialMetricAtlas Q)(o:RestActualSpatialClosedOrientedTwo B)
    (P:RestActualNativeSection B H.outside)(F:ActualC30RMarkedSpinLift B)(p₀:Q)
    (frame:ActualGenuineWholeTailSpinFrame F (B.chart p₀))
    {t R:Q→ℝ}{E₀ Z₀:RestActualSpatialDivergenceField B}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E₀ Z₀)(G₁:ActualHorizontalPairedFirstGeometry G)
    (sym:∀p y,y∈(B.chart p).target→∀i j,B.metric p y i j=B.metric p y j i)
    (pos:∀p y,y∈(B.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (B.metric p y) v)
    (sf:∀p y,y∈(B.chart p).target → F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (B.metric p y))
    (conn:∀p,SimplyConnectedSpace (B.chart p).source)
    (trans:∀p q x,x∈(B.chart p).source∩(B.chart q).source → ContDiffAt ℝ ∞ (B.transition p q) (B.chart p x))
    (oHand:∀p,o.sign p (B.chart p p)=G.sigma p)
    (oU:∀p y,y∈(B.chart p).target → o.sign p y*o.sign p y=1)
    (wc:Continuous (fun q=>commonDefectWeight (G.S q)))(dc:Continuous (fun q=>defectQuadratic (G.S q)))
    (pRead:∀q,(G.S q).p=knActualPhysicalOriginalRadialPotential H N q)
    (iu:I)(r₁:ℝ)
    (native:∀q∈(Cu iu).U,q∈(B.chart p₀).source ∧
      actualSpinRawOriginalCollarClock (Cu iu) q=Real.log ‖B.chart p₀ q‖)
    (back:∀y:V,r₁≤‖y‖ → y∈(B.chart p₀).target ∧ (B.chart p₀).symm y∈(Cu iu).U)
    (raw:letI:ChartedSpace V Q:=B.actualSamePhysicalChartedSpace;
      ∀i,ContMDiffOn CutModel RModel ∞ (actualSpinRawOriginalCollarClock (Cu i)) (Cu i).U)
    (endPrices:∀F':ActualC30RMarkedSpinLift B,∀i,
      C30RTod2ActualFiveDiracSlabPrices B F' E₀ Z₀ (Cu i).U (actualSpinRawOriginalCollarClock (Cu i)))
    {r₀:ℝ}(k:OpenPartialHomeomorph Q V)(view:B.chart p₀=k∨B.chart p₀=knActualReflectedPhysicalOrbitChart k)
    (target:k.target={z:V|r₀<‖z‖})(rad:N.productRadius≤r₀)
    (cut:∀z∈k.target,(N.product (0,k.symm z)).val=
      restMassActualOriginalHarmonicTailPoint H N.a N.a0 N.m N.A.inverseChart (restTimeWrittenSlice τ z))
    (vInf SPre RPre APre:ℝ)(Ap:0≤APre)(nPre:ℕ)(η:(x:M) → TVec x):
    letI:∀j,ChartedSpace Ω (Y j):=ch
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let σ:Q → H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q → M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let n:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    let forms:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ
    let β:MetricField M:=fun m=>(forms m).2
    let omegaField:MetricField M:=fun m=>(forms m).1
    let b:((m:M) → TVec m→L[ℝ]ℝ):=fun m=>met m (N.a⁻¹ • H.T m)
    let u:=fun z=>(N.a⁻¹)⁻¹*(N.product.symm (σ (k.symm z))).1-vInf
    (∀j (y:Y j),ContMDiffOn PC PC ∞ (chartAt Ω y) (chartAt Ω y).source) →
    (∀j (y:Y j),ContMDiffOn PC PC ∞ (chartAt Ω y).symm (chartAt Ω y).target) →
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ → P.lift=κ →
    (∀p y,y∈(B.chart p).target → B.metric p y=P.nativeForm met p y) →
    (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H N σ B θ q
      (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (B.chart q) (B.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (B.chart q).symm (B.chart q).target) →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q v,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,0<n q) → (∀q,(G.S q).n=n q) →
    (∃q:ℕ → Q,Tendsto (fun k=>(G.S (q k)).n) atTop (𝓝 0)) →
    (∀q j,E₀.vector q (B.chart q q) j=G.sigma q*
      restActualSpatialCyclicDensity (P.nativeForm β q (B.chart q q)) j/actualHorizontalChartDensity (B.metric q) (B.chart q q)) →
    Z₀.vector=knActualPhysicalRaisedSectionCurvatureOnShift P omegaField b →
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContDiffOn ℝ ∞ u {z:V|SPre<‖z‖} → RestActualExteriorFirstJetRate u (1/2:ℝ) →
    (∀z:V,RPre<‖z‖→|graphCoreLaplacian u z|≤APre*((1+Real.log ‖z‖)^nPre*‖z‖^(-(7/2):ℝ)) ∧
      ∀i j:Ix3,|actualGraphAxisDerivative j (graphDir (endUnitAxis i) u) z|≤APre*‖z‖^(-(5/2:ℝ)+1/24)) →
    (∀q,defectQuadratic (G.S q)=0) ∧
    (∀q,G₁.K q=0 ∧ E₀.divergence q=0) ∧
    (∃B≥0,∀q,|R q|≤B) ∧
    ∀q,Nonempty (ActualLocalImprovedLimitAtPoint B (fun x=>Real.log ((G.S x).p+(G.S x).n)) q):=by
  classical
  letI:∀j,ChartedSpace Ω (Y j):=ch
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro σ κ met n forms β omegaField b₀ u angF angB sec ss pl written book cf cb unit orth positive nr slow electric rotate kf kb us uj estimates
  let L:=fun j=>Real.exp (-(T.W j).lower)
  let charts:=fun j=>c30rTod2TheTrueRegularPositiveProductOfItsOwnCofinalLogCollar (T.W j)
  let D:=theSameActualRegularFiniteFaceAttachment (fun j=>(T.W j).U) L charts T.disjointRooms
  let V₀:=fun j=>range (D.collar j)
  let room(j:J):V₀ j≃ₜY j×Ico (0:ℝ) (L j):=(D.collar_openEmbedding j).isEmbedding.toHomeomorph.symm
  let original(j:J):V₀ j≃ₜActualEndUnitSphere×Ico (0:ℝ) (L j):=
    (room j).trans ((angle j).prodCongr (Homeomorph.refl _))
  let b:=actualSpinOriginalFiniteCompactBoundaryHeight V₀ L T.a original
  let X:=ActualSpinCompactHeightDouble b
  let r:=actualSpinSignedCompactHeightDouble b
  let ρ:=actualSpinTrueCompactHeightDoubleReflection b
  let U:Set X:={x|0<r x}
  let Uo:IsOpen U:=isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  let project:=actualSpinProjectCompactHeightDouble b
  obtain ⟨t2,t2X,scX,bc,bn,compact,seamOld⟩:=
    c30rTod2_the_same_actual_regular_attachment_has_its_own_hausdorff_countable_space_and_compact_zero_face
      Y T.W T.disjointRooms angle T.a T.ap T.small
  letI : T2Space D.Space := t2
  letI : T2Space X := t2X
  letI : SecondCountableTopology X := scX
  have ks:ContMDiff CutModel STModel ∞ κ:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
  obtain ⟨J₀⟩:=
    c30rTod2_all_the_actual_finite_angular_rooms_build_their_real_signed_crossings_on_one_original_attachment
      N Qe one qa qb qψ θ w gap Y ch e T angle p₀ sec ss ks
  letI : Nonempty U := J₀.positivePoints
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty X := ⟨(J₀.π.symm p₀).val⟩
  let mo(j:J):Y j:=Classical.choice inferInstance
  have Vopen(j:J):IsOpen (V₀ j):=(D.collar_openEmbedding j).isOpen_range
  have Vsep:Pairwise (fun i j=>Disjoint (V₀ i) (V₀ j)):=by
    intro i j hi
    exact D.distinct_collar_ranges hi
  obtain ⟨A,Fx,hand,Fhalf,L',hp,hm,iso,_,_,_,frameHalf,negative,handRead,hu,mark,sm,sy,chosen,
    ⟨part⟩,HX,fw,bw,good,null,pre,Ksm,sCal,G',G₁',same⟩:=
    c30rTod2_the_same_actual_attached_finite_crossings_own_their_measured_Gauss_Spin_double_and_all_its_native_chart_directions
      N Qe θ w Y ch e T V₀ Vopen L T.small Vsep original room (fun _ _=>rfl) mo cycles bc bn compact
      project D.old J₀ B o P p₀ F frame G G₁ pl cf cb conn written oU
      (fun p y h=>by rw [oHand p];exact sf p y h) sym pos oHand
  letI : ChartedSpace V X := A.actualSamePhysicalChartedSpace
  letI : IsManifold CutModel ∞ X := HX
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H:=V) X
  letI : NormalSpace X := inferInstance
  letI : SigmaCompactSpace X := inferInstance
  have HQ:letI:ChartedSpace V Q:=B.actualSamePhysicalChartedSpace;IsManifold CutModel ∞ Q:=
    B.actual_same_physical_charts_make_the_genuine_smooth_manifold (fun f g q hf hg=>trans f g q ⟨hf,hg⟩)
  have sep:Pairwise (fun i j=>Disjoint ((Cu i).U:Set Q) ((Cu j).U:Set Q)):=by
    intro i j ne
    exact allSep (show Sum.inl i≠(Sum.inl j:I⊕J) from fun eq=>ne (Sum.inl.inj eq))
  obtain ⟨away,eπ,K⟩:=
    c30rTod2_the_same_actual_finite_caps_compactify_the_original_exhaustion_without_changing_the_unbounded_collars
      Z Y Cu T.W T.disjointRooms angle T.a T.ap T.small t2 bc bn seamOld J₀.π J₀.projectPositive
      d late allSep core
  let eh:=actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn
  let e₀:=eh.symm.trans J₀.π
  have hp₀:∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo (eh.trans e₀) B p:=by
    rw [eπ];exact hp
  have hm₀:∀p:U,A.metric p.val=B.metric ((eh.trans e₀) p):=by rw [eπ];exact hm
  have hn₀:∀p:U,A.chart (ρ p.val)=ρ.toOpenPartialHomeomorph.trans (actualSpinOriginalChartInThePositiveHalf U Uo (eh.trans e₀) B p):=by
    rw [eπ];exact fun p=>(negative p).1
  have mark₀:∀p:U,Fx.coframe p.val=Fhalf.coframe ((eh.trans e₀) p):=by rw [eπ];exact frameHalf
  letI : Nonempty (actualSpinGenuineOriginalOpenHalfOfConstructedDouble b) := ⟨(eh.trans e₀).symm p₀⟩
  obtain ⟨Du,dt,dw,even,carry,Vmax,Vpos,vol,curv,grad,bounds⟩:=
    the_same_actual_logarithmic_roster_produces_one_whole_measured_dirac_height_and_all_its_labelled_prices_from_the_original_open_half_alone
      (b:=b) bc bn e₀ A B Cu (fun i=>d (.inl i)) deep dp (fun _=>(1/2:ℝ)) (fun _=>by norm_num) away sep Fx Fhalf E₀ Z₀
      K HX HQ hp₀ hm₀ hn₀ mark₀ raw (endPrices Fhalf)
  let p:U:=J₀.π.symm p₀
  have pEq:J₀.π p=p₀:=J₀.π.apply_symm_apply p₀
  have peq:(eh.trans e₀) p=p₀:=(congrArg (fun g:U≃ₜQ=>g p) eπ).trans pEq
  have nRead:∀q∈(Cu iu).U,q∈(B.chart ((eh.trans e₀) p)).source ∧
    actualSpinRawOriginalCollarClock (Cu iu) q=Real.log ‖B.chart ((eh.trans e₀) p) q‖:=by rw [peq];exact native
  have nBack:∀y:V,r₁≤‖y‖ → y∈(B.chart ((eh.trans e₀) p)).target ∧ (B.chart ((eh.trans e₀) p)).symm y∈(Cu iu).U:=by
    rw [peq];exact back
  obtain ⟨inside,tail,radial,last⟩:=
    the_actual_physically_filled_double_keeps_its_original_positive_harmonic_chart_and_both_exact_growing_Dirac_radius_rows
      bc bn e₀ A B Du iu (Cu iu) (d (.inl iu)) r₁ (1/2) (dp iu) (by norm_num) (away iu) p
      hp₀ (dt (false,iu)) (dw (false,iu)) nRead nBack
  let Bound (g:U≃ₜQ)
      (gchart:∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo g B p)
      (gmetric:∀p:U,A.metric p.val=B.metric (g p)):Prop:=
    ∀i,∃c:ℝ,0≤c ∧ ∀ᶠx in Du.markedEndFilter i,∀h:x∈U,
      |(actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf g B gchart gmetric E₀).pairing (Du.height∘Subtype.val) ⟨x,h⟩|≤c ∧
      |(actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf g B gchart gmetric Z₀).pairing (Du.height∘Subtype.val) ⟨x,h⟩|≤c
  have transport (g:U≃ₜQ)
      (gchart:∀p:U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo g B p)
      (gmetric:∀p:U,A.metric p.val=B.metric (g p))
      (eq:g=J₀.π) (price:Bound g gchart gmetric):Bound J₀.π hp hm:=by
    subst g
    exact price
  have bnd:Bound J₀.π hp hm:=transport (eh.trans e₀) hp₀ hm₀ eπ bounds
  obtain ⟨idx,trace⟩:=slow
  let inn:ℕ → U:=J₀.π.symm∘idx
  have lim:Tendsto (fun j=>(G'.S (inn j)).n) atTop (𝓝 0):=by
    apply trace.congr
    intro j
    change (G.S (idx j)).n=(G'.S (J₀.π.symm (idx j))).n
    rw [(same (J₀.π.symm (idx j))).1,J₀.π.apply_symm_apply]
  have rcont:Continuous r:=continuous_snd.comp continuous_subtype_val
  have flip(x:X):r (ρ x)= -r x:=rfl
  have invol(x:X):ρ (ρ x)=x:=Subtype.ext (Prod.ext rfl (neg_neg _))
  have fix(x:X)(h:r x=0):ρ x=x:=Subtype.ext (Prod.ext rfl (show -r x=r x by rw [h,neg_zero]))
  have pot(q:Q):(G.S q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re:=by
    have each:=kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential H N σ sec mp
    exact (pRead q).trans (congrFun each.1 q).symm
  have view₀:B.chart (J₀.π p)=k∨B.chart (J₀.π p)=knActualReflectedPhysicalOrbitChart k:=by rw [pEq];exact view
  exact c30rTod2_the_same_original_Gauss_and_Spin_book_of_one_uncut_section_pays_its_measured_Dirac_equality_on_its_actual_reflecting_double
    N Qe mp θ w Y ch e T U Uo ρ r project D.old V₀ J₀ B P G G₁ η A Fx part hp hm sm fw bw
    (fun q z h=>(sy q z h).1) (fun q z h=>(sy q z h).2) hand hu handRead (fun q z _=>mark q z)
    good iso invol chosen Ksm rcont rfl flip fix (fun _=>rfl) Vsep angF angB pre null
    Du (false,iu) even p tail inside radial _ last k view₀ target rad cut vInf SPre RPre APre Ap nPre
    G' G₁' same sCal wc dc inn lim Vmax Vpos vol curv grad carry bnd sec ss pl G.threshold pRead book cf cb sym pos
    unit orth positive nr pot electric rotate kf kb us uj estimates

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_same_actual_finite_attachment_and_all_its_remaining_original_logarithmic_ends_pay_the_full_measured_dirac_equality
