import C30RSeatHorizontalCurvatureTrace
import C30RSeatHorizontalGaussSkew
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}




set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The square of the VERY SAME physical normal derivative in the
actual local transformed electrovacuum.  The original twist, lapse,
symmetric shape and metric are computed from this single height;
no tetrad, connection, or skew-price witness is requested. -/
theorem c30rActualRegisteredNormalSquareIsTheHorizontalRaychaudhuriPrice
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let z:=c30rHeightPoint w b
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let e:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let K:=c30rLeviCivitaShape A n z e
    let Ω:=c30rTrueHorizontalCurvature D Q p s w b
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    let B:=chartCovariantVectorSlot A n z
    chartCLMTrace (B.comp B)=((h⁻¹*K)*(h⁻¹*K)).trace+(N/2)^2*((h⁻¹*Ω)*(h⁻¹*Ω)).trace := by
  intro z v A n e h K Ω N B
  let F₀:Ix4→SpaceTimeModel:=Fin.cases (n z) e
  let C:R4:=Matrix.of (fun i j=>F₀ j i)
  have sC:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=spa.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨nor,vd,vt⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  obtain ⟨jet,det,sy,nd,un⟩:=c30rActualRankFieldAndNormalJets D Q p s sC w z hz hf dd hp v nor vd
  obtain ⟨perp,pair,inv⟩:=c30rMeasuredRankTrueHorizontalFrame D Q p s sC v w b (wd.differentiableAt (by norm_num)) hz hf nor.self_of_nhds hp
  have sym:=c30rJetMetricPairSym A z (sy z)
  change ∀i j,chartB A z (e i) (e j)=h i j at pair
  change ∀i,chartB A z (n z) (e i)=0 at perp
  have hs':h.transpose=h:=by ext i j; change h j i=h i j;rw [←pair,←pair,sym]
  have hi:h⁻¹.transpose=h⁻¹:=by rw [Matrix.transpose_nonsing_inv,hs']
  have ks:K.transpose=K:=by
    ext i j;change (2:ℝ)⁻¹*(_+_)= _;change (2:ℝ)⁻¹*(chartB A z (e j) (B (e i))+chartB A z (e i) (B (e j)))=(2:ℝ)⁻¹*(chartB A z (e i) (B (e j))+chartB A z (e j) (B (e i)));ring
  have alt:Ω.transpose= -Ω:=by ext i j; exact c30rTrueHorizontalCurvatureSkew D Q p s w b j i
  have gram:C.transpose*A z*C=actualGraphOneAxisBlock (-1) h:=by
    ext i j;rw [actualGraph_native_frame_matrices_read_the_true_bilinear_slots A z F₀ F₀ i j]
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact un.self_of_nhds
    · exact perp j
    · change chartB A z (e i) (n z)=0;rw [sym,perp]
    · exact pair i j
  have col(i j:Ix4):(C.transpose*A z*fluxTransferMatrix B*C) i j=chartB A z (F₀ i) (B (F₀ j)):=by
    rw [Matrix.mul_assoc (C.transpose*A z),actualGraph_native_connection_matrix_reads_each_true_frame_column B F₀]
    exact actualGraph_native_frame_matrices_read_the_true_bilinear_slots A z F₀ (B∘F₀) i j
  have n0(j:Ix4):(C.transpose*A z*fluxTransferMatrix B*C) 0 j=0:=(col 0 j).trans (c30rOriginalUnitNormalKillsActualNormalDerivative A n z (F₀ j) jet det.ne sy nd un)
  have ta(i j:Ix3):(C.transpose*A z*fluxTransferMatrix B*C) i.succ j.succ=(K+(-N/2) • Ω) i j:=by
    rw [col];change chartB A z (e i) (B (e j))=K i j+(-N/2)*Ω i j
    have sK:K j i=K i j:=congrArg (fun m:Matrix Ix3 Ix3 ℝ=>m i j) ks
    have sΩ:Ω j i= -Ω i j:=congrArg (fun m:Matrix Ix3 Ix3 ℝ=>m i j) alt
    have pay:=c30rMeasuredNormalDerivativePaysItsActualThetaBracket D Q p s hs w b wd hz hf hp W l F orient good st fs time phys j i
    change chartB A z (B (e j)) (e i)=K j i+N*Ω j i/2 at pay
    rw [sym,sK,sΩ] at pay;linarith only [pay]
  rw [chartCLMTrace_matrix,fluxTransferMatrix_comp,c30rSquareInPhysicalNormalFrame (A z) C (fluxTransferMatrix B) h (K+(-N/2) • Ω) inv gram n0 ta,
    c30rHorizontalMetricTraceSplitsItsSkew h⁻¹ K Ω (-N) hi ks alt]
  ring

#print axioms c30rActualRegisteredNormalSquareIsTheHorizontalRaychaudhuriPrice
end
end EMClassification.Tod4


