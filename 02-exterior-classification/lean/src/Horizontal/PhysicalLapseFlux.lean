import C30RSeatHorizontalTrueVectorFlux
import C30RSeatHorizontalTranslatedJet
import C30RSeatHorizontalClockGerm
import C30RSeatHorizontalNativeSmoothRank
import C30RSeatHorizontalConnectionJet
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The actually differentiated normal gives a stationary acceleration
of its OWN Levi-Civita connection. The manuscript's lapse-weighted
divergence is here in the true spacelike height metric, not a new
equation supplied to the contact argument. -/
theorem c30rGenuineRegisteredAccelerationPaysItsOwnIntrinsicLapseDivergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Ico (0:ℝ) 1) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ ∞ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b))
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (good:W.c30rPrimitive Q s l) (st:∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs:ContDiffAt ℝ ∞ F (c30rHeightPoint w b)) (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let z:=c30rHeightPoint w b
    let v:=c30rReadOne F l
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let h:=c30rTrueInducedHorizontalGram D Q p s w
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w
    let acc:=fun y=>chartCovariantVectorSlot A n y (n y)
    let Z:SpaceModel→Ix3→ℝ:=fun y i=>N y*acc (c30rHeightPoint w y) i.succ
    actualHorizontalIntrinsicDivergence h Z b=N b*chartVectorDivergence A acc z := by
  intro z v A n h N acc Z
  have sc:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.le⟩
  have wz:ContDiffAt ℝ ∞ w (c30rSpatialProjection z):=(show c30rSpatialProjection z=b from c30rHeightPoint_spatial w b).symm ▸ wd
  have dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z):=(wz.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have vs(i:Ix4):ContDiffAt ℝ ∞ (fun x=>v x i) z:=c30rGraphGaugeIsSmoothInTheSameRegister W Q s l good F z fs phys.self_of_nhds.1 i
  obtain ⟨sm,nc⟩:=c30rTrueSmoothRankAndNormal D Q p s sc w z wz hz hf hp v vs
  obtain ⟨norm,vd,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  obtain ⟨jet,dg,sy,nd,_⟩:=c30rActualRankFieldAndNormalJets D Q p s sc w z hz hf dd hp v norm vd
  have st0:=c30rRealTimedPullbackPreservesTheWholeNormalGerm D Q p s w z hz W l F st (fs.of_le (by norm_num)) time (phys.mono (fun _ h=>h.1))
  have tim:=c30rRealStationaryMetricPreservesItsOwnAcceleration A n z (sm.of_le (by norm_num)) (nc.of_le (by norm_num)) st0
  obtain ⟨_,gd,_,_,_⟩:=c30rWrittenMetricC2CreatesItsConnection A z (sm.of_le (by norm_num)) dg.ne sy
  have vj:DifferentiableAt ℝ acc z:=by
    change DifferentiableAt ℝ (fun y=>fderiv ℝ n y (n y)+chartGamma A y (n y) (n y)) z
    exact (((nc.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).clm_apply nd).add ((gd.clm_apply nd).clm_apply nd)
  exact c30rTrueStationaryGraphFluxAgreesWithItsIntrinsicLeviCivitaDivergence D Q p s sc v w b (wd.of_le (by norm_num)) hz hf norm hp vd acc vj tim

#print axioms c30rGenuineRegisteredAccelerationPaysItsOwnIntrinsicLapseDivergence
end
end EMClassification.Tod4
