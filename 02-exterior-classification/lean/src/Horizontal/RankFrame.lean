import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalGenuineGram
import C30RSeatHorizontalNativeFramePair
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rMeasuredRankNormalUnitAt (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (f:GraphSlopeField) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (norm:v z 0=1-c30rOriginalActiveD D Q p s z) (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) f z):
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v f
    chartB A z (n z) (n z)= -1 := by
  intro A n
  let G:=c30rGSharpFromOriginal D Q p s
  let ν:=stationaryGraphNormalCoord G f z
  let L:=c30rSourceL D Q p s z
  let t:=L^(-(1/3):ℝ)
  let k:=L^(-(2/3):ℝ)
  have lp:0<L:=c30rTrueGlobalLPositive Q s hs _ hf
  have k0:k≠0:=(Real.rpow_pos_of_pos lp _).ne'
  have t2:t*t=k:=by unfold t k;rw [←Real.rpow_add lp];norm_num
  have old:chartB G z ν ν= -1:=(c30rEveryTangentReadsRaisedNormal G f z (c30rPhysicalSharp_symmetric D Q p s z) hp).1
  have e:=c30rTrueNativeLiftToSharpBilinear D Q p s hs v z hz hf norm (t • ν) (t • ν)
  change k*chartB A z (n z) (n z)=chartB G z (t • ν) (t • ν) at e
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,old,←mul_assoc,t2] at e
  exact mul_left_cancel₀ k0 e

def c30rNativeHorizontalGraphColumn (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (z:SpaceTimeModel) (i:Ix3):SpaceTimeModel:=
  c30rNativeGaugeLift (c30rSourceMetric D p) z (c30rSourceLambda s) (c30rSourceL D Q p s z) (v z)
    (c30rGraphTangentColumn (c30rHeightSlope w z) i)

theorem c30rMeasuredRankTrueHorizontalFrame (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (v:SpaceTimeModel→V4) (w:SpaceModel→ℝ) (b:SpaceModel)
    (wd:DifferentiableAt ℝ w b) (hz:c30rInsideSource H p (c30rHeightPoint w b)) (hf:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (norm:v (c30rHeightPoint w b) 0=1-c30rOriginalActiveD D Q p s (c30rHeightPoint w b))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) (c30rHeightPoint w b)):
    let z:=c30rHeightPoint w b
    let A:=c30rSourceRankField D Q p s v
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E:=c30rNativeHorizontalGraphColumn D Q p s v w z
    let h:=c30rTrueInducedHorizontalGram D Q p s w b
    (∀i,chartB A z (n z) (E i)=0) ∧ (∀i j,chartB A z (E i) (E j)=h i j) ∧ IsUnit h.det := by
  intro z A n E h
  let G:=c30rGSharpFromOriginal D Q p s
  let f:=c30rHeightSlope w
  let ν:=stationaryGraphNormalCoord G f z
  let U:=fun i=>c30rGraphTangentColumn (f z) i
  let L:=c30rSourceL D Q p s z
  let t:=L^(-(1/3):ℝ)
  let k:=L^(-(2/3):ℝ)
  have k0:k≠0:=(Real.rpow_pos_of_pos (c30rTrueGlobalLPositive Q s hs _ hf) _).ne'
  have old:=c30rEveryTangentReadsRaisedNormal G f z (c30rPhysicalSharp_symmetric D Q p s z) hp
  have induced:=c30rTrueTwoInducedGraphGrams D Q p s w b wd hz
  refine ⟨?_,?_,isUnit_iff_ne_zero.mpr (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s hs w b wd hz hf hp).1.ne'⟩
  · intro i
    have zero:=c30rTrueHeightConormalKillsActualTangent w b (endUnitAxis i) wd
    rw [c30rTrueTangentColumnOfHeight w b wd i] at zero
    have Gperp:chartB G z ν (U i)=0:=(old.2 (U i)).trans (by rw [zero,mul_zero])
    have law:=c30rTrueNativeLiftToSharpBilinear D Q p s hs v z hz hf norm (t • ν) (U i)
    change k*chartB A z (n z) (E i)=chartB G z (t • ν) (U i) at law
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,Gperp,mul_zero] at law
    exact (mul_eq_zero.mp law).resolve_left k0
  · intro i j
    have law:=c30rTrueNativeLiftToSharpBilinear D Q p s hs v z hz hf norm (U i) (U j)
    change k*chartB A z (E i) (E j)=chartB G z (U i) (U j) at law
    apply mul_left_cancel₀ (a:=k) k0
    exact law.trans ((c30rSharpGramIsOnTheActualGraphColumns G f z i j).symm.trans (congrArg (fun F:Matrix Ix3 Ix3 ℝ=>F i j) induced))

#print axioms c30rMeasuredRankTrueHorizontalFrame
end
end EMClassification.Tod4
