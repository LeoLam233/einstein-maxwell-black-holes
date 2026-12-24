import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalNativeBracket
import C30RSeatHorizontalGraphPrimitiveCurl
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rHorizontalPrescriptionReadsItsOwnClockColumn (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (i:Ix3):
    let z:=c30rHeightPoint w b
    let P:=c30rTruePrescribedSpatialOne D Q p s w
    let W:=sectionPullOne (c30rHeightPoint w) (fun x=>c30rGaugeOne (v x))
    P i b=c30rTrueLiftVerticalCoefficient D Q p s v w i z-fderiv ℝ w b (endUnitAxis i)+W b (endUnitAxis i) := by
  intro z P W
  let g:=c30rSourceMetric D p
  let T:=eAxis 0
  let L:=c30rSourceL D Q p s z
  let U:=c30rGraphTangentColumn (c30rHeightSlope w z) i
  let r:=c30rSourceRoom D p
  let y:=r z
  let J:SpaceTimeModel→L[ℝ]TVec y:=mfderiv STModel STModel r z
  let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  have tj:J T=H.T y:=c30rSourceClockIsOriginal D p z hz
  have ju:S (endUnitAxis i)=J U:=c30rTrueNativeGraphColumn D p w b wd hz i
  have old:chartB g z T U=H.g y (J T) (J U):=c30rNativeTensorFromActualChartRows H.g g r z (fun _ _=>rfl) T U
  have prs:P i b=(-c30rSourceLambda s*L)*chartB g z T U:=by
    change (-c30rSourceLambda s*L)*H.g y (H.T y) (S (endUnitAxis i))=_
    rw [old,tj,ju]
  have clock:c30rHeightSlope w z i=fderiv ℝ w b (endUnitAxis i):=by
    change fderiv ℝ w (c30rSpatialProjection z) _=_;rw [show c30rSpatialProjection z=b from c30rHeightPoint_spatial w b]
  have gslot:W b (endUnitAxis i)=c30rGaugeOne (v z) U:=congrArg (c30rGaugeOne (v z)) (c30rTrueTangentColumnOfHeight w b wd i)
  rw [prs,gslot]
  change _=(c30rHeightSlope w z i+((_)*chartB g z T U-c30rGaugeOne (v z) U))-fderiv ℝ w b (endUnitAxis i)+c30rGaugeOne (v z) U
  rw [clock];ring

theorem c30rCovectorSlotEvaluatesItsOwnFirstJet {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (a:E→V→L[ℝ]ℝ) (b u:E) (v:V) (ad:DifferentiableAt ℝ a b):
    fderiv ℝ (fun x=>a x v) b u=fderiv ℝ a b u v := by
  have h:=(ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp b ad.hasFDerivAt
  exact congrArg (fun m:E→L[ℝ]ℝ=>m u) h.fderiv

/-- The full true horizontal bracket in the registered electrovac
gauge is EXACTLY the primitive-independent curvature of the real
original theta on the actual height graph. No zero period and no
integrability of the horizontal planes is assumed. -/
theorem c30rActualElectrovacBracketIsOriginalThetaCurvature
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x) (i j:Ix3):
    let z:=c30rHeightPoint w b
    let E:=fun k x=>c30rNativeHorizontalGraphColumn D Q p s (c30rReadOne F l) w x k
    chartTrueFieldBracket (E i) (E j) z=c30rTrueHorizontalCurvature D Q p s w b i j • (Real.sqrt (1-s^2) • eAxis 0) := by
  intro z E
  let I:=c30rHeightPoint w
  let v:=c30rReadOne F l
  let P:=c30rTruePrescribedSpatialOne D Q p s w
  let C:=c30rTrueLiftVerticalCoefficient D Q p s v w
  let a:=fun x=>c30rGaugeOne (v x)
  let A:=sectionPullOne I a
  let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  let θ:=actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s (c30rLocalGraphInSpacetime D p w b)
  let t:=Real.sqrt (1-s^2)
  have t0:t≠0:=(Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])] : 0<1-s^2)).ne'
  have sC:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have spa:c30rSpatialProjection z=b:=c30rHeightPoint_spatial w b
  have dd:DifferentiableAt ℝ (fderiv ℝ w) b:=(wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have Is:ContDiffAt ℝ 2 I b:=actualAxisRepack.symm.contDiff.contDiffAt.comp b (wd.prodMk contDiffAt_id)
  have Id:=Is.differentiableAt (by norm_num)
  have dI:DifferentiableAt ℝ (fderiv ℝ I) b:=(Is.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have vg:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have ad:DifferentiableAt ℝ a z:=by
    unfold a c30rGaugeOne;apply DifferentiableAt.fun_sum;intro k hk;exact (vg.2.1 k).smul (differentiableAt_const _)
  have AD:DifferentiableAt ℝ A b:=(ad.comp b Id).clm_comp dI
  have wd₁:∀ᶠ x in 𝓝 b,DifferentiableAt ℝ w x:=(wd.eventually (by norm_num)).mono (fun _ e=>e.differentiableAt (by norm_num))
  have inside:∀ᶠ x in 𝓝 b,c30rInsideSource H p (I x):=Id.continuousAt.eventually ((c30rInsideSourceOpen H p).mem_nhds hz)
  have dc (k:Ix3):DifferentiableAt ℝ (C k∘I) b:=
    ((c30rTrueVerticalCoefficientJets D Q p s sC w z hz hf (spa.symm ▸ dd) v vg.2.1 vg.2.2 k).1).comp b Id
  have ident (k:Ix3):P k=ᶠ[𝓝 b]fun x=>(C k∘I) x-fderiv ℝ w x (endUnitAxis k)+A x (endUnitAxis k):=by
    filter_upwards [wd₁,inside] with x de ix
    exact c30rHorizontalPrescriptionReadsItsOwnClockColumn D Q p s v w x de ix k
  have dcol (k m:Ix3):fderiv ℝ (P k) b (endUnitAxis m)=fderiv ℝ (C k∘I) b (endUnitAxis m)-
      fderiv ℝ (fderiv ℝ w) b (endUnitAxis m) (endUnitAxis k)+fderiv ℝ A b (endUnitAxis m) (endUnitAxis k):=by
    have cw:=(ContinuousLinearMap.apply ℝ ℝ (endUnitAxis k)).hasFDerivAt.comp b dd.hasFDerivAt
    have ca:=(ContinuousLinearMap.apply ℝ ℝ (endUnitAxis k)).hasFDerivAt.comp b AD.hasFDerivAt
    exact DFunLike.congr_fun (((ident k).fderiv_eq).trans (((dc k).hasFDerivAt.sub cw).add ca).fderiv) _
  have dtheta:=c30rActualPrimitiveOnHeightHasTheOriginalSpatialCurl D Q p s w b wd hz W l F orient good (fs.of_le (by norm_num)) phys i j
  change fderiv ℝ A b (endUnitAxis i) (endUnitAxis j)-fderiv ℝ A b (endUnitAxis j) (endUnitAxis i)=θ (S (endUnitAxis i)) (S (endUnitAxis j)) at dtheta
  have hess:=wd.isSymmSndFDerivAt (by norm_num) (endUnitAxis i) (endUnitAxis j)
  have br:=c30rGenuineHorizontalLiftBracketIsTheTrueGraphCurl D Q p s sC w b wd hz hf v vg.2.1 vg.2.2 i j
  rw [br,smul_smul]
  apply congrArg (fun k:ℝ=>k • eAxis 0)
  change _=((fderiv ℝ (P j) b (endUnitAxis i)-fderiv ℝ (P i) b (endUnitAxis j)-θ (S (endUnitAxis i)) (S (endUnitAxis j)))/t)*t
  rw [div_mul_cancel₀ _ t0,dcol,dcol,←dtheta,hess];ring

#print axioms c30rActualElectrovacBracketIsOriginalThetaCurvature
end
end EMClassification.Tod4
