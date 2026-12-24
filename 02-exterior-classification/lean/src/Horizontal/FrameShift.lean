import C30RSeatHorizontalTrueOrthonormal
import C30RSeatHorizontalPhysicalKillingSplit
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



open Tod3.SpinClifford
open Tod3.PairedGeometry
theorem c30rOrthonormalizingABasisChangesTheShiftByItsTrueInverse
    (C:Matrix Ix3 Ix3 ℝ) (inv:IsUnit C.det) (e:Ix3→SpaceTimeModel) (X:V3):
    (∑i,(C *ᵥ X) i • (∑j,C⁻¹ j i • e j))=∑k,X k • e k := by
  have back:C⁻¹ *ᵥ (C *ᵥ X)=X:=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul C inv,Matrix.one_mulVec]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j hj
  rw [←Finset.sum_smul]
  have b:=congrFun back j
  change (∑i,C⁻¹ j i*(C *ᵥ X) i)=X j at b
  rw [←b];congr 1;apply Finset.sum_congr rfl;intro k hk;ring

/-- The canonical orthonormal tetrad recovers the geometric stationary
shift, not a separately supplied three-vector. -/
theorem c30rTrueGraphClockSplitsInItsCanonicalOrthonormalTetrad
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b)
    (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (norm:v (c30rHeightPoint w b) 0=1-c30rOriginalActiveD D Q p s (c30rHeightPoint w b)) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w) z
    let e:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    let N:=c30rOriginalMeasuredGraphLapse D Q p s w b
    let X:=c30rGenuineHorizontalShift D Q p s w b
    let C:=actualSpinCoframe h
    let T:Ix4→SpaceTimeModel:=Fin.cases n (fun i=>∑j,C⁻¹ j i • e j)
    let y:=horizontalFrameY N (C *ᵥ X)
    Real.sqrt (1-s^2) • eAxis 0=∑i,y i • T i := by
  intro z n e h N X C T y
  have pC:0<C.det:=(c30rPhysicalPositiveHorizontalGramMakesItsOwnFrame D Q p s hs w b wd hz hf hp).2.1
  have shift:=c30rPhysicalGeneratorDecomposesWithTheOriginalHorizontalShift D Q p s hs v w b hz hf norm hp
  rw [Fin.sum_univ_succ];change _=N • n+∑i,(C *ᵥ X) i • (∑j,C⁻¹ j i • e j)
  rw [c30rOrthonormalizingABasisChangesTheShiftByItsTrueInverse C (isUnit_iff_ne_zero.mpr pC.ne')];exact shift

#print axioms c30rTrueGraphClockSplitsInItsCanonicalOrthonormalTetrad
end
end EMClassification.Tod4
