import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TEMPORAL_FILLED_STATIONARY_METRIC_PRODUCES_THE_SPATIAL_ATLAS_AND_L2_DENSITY_FOR_ITS_OWN_MAXIMAL_EQUATION
import C30RTod5JointPhysicalADMAtlas

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- A true stationary nonpolynomial family on the *same* smooth
compact double and its actual fixed clock. The reference A
keeps the original density of the equation; it is not reselected
at every parameter. G stores the full sharp tensor, including
its physical time-space entries. -/
structure C30RTod5ActualSameFillingSharpFamily (A : ActualSpatialMetricAtlas B) where
  G : ℝ→B→SpaceModel→Matrix Ix4 Ix4 ℝ
  smooth : ∀ s p i j,ContDiffOn ℝ ∞ (fun y=>G s p y i j) (A.chart p).target
  negative : ∀ s p y,y∈(A.chart p).target→(G s p y).det<0
  symmetric : ∀ s p y,y∈(A.chart p).target→(G s p y).transpose=G s p y
  transition : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    ContDiffAt ℝ 2 (A.transition p q) (A.chart p x)
  sameMetric : ∀ s p q x,x∈(A.chart p).source∩(A.chart q).source→
    let C := actualFillingStationaryBlock (actualSpatialJacobian (A.transition p q) (A.chart p x))
    G s p (A.chart p x)=C.transpose*G s q (A.chart q x)*C

/-- Write the actual transformed metric into the native solver.
There is no *additional* auxiliary shift variation. This does
not mean that the physical sharp shift vanishes: it is already
in all sixteen entries of the unchanged G(s). -/
def C30RTod5ActualSameFillingSharpFamily.nativeSharp
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) : ActualFillingNativeADMAtlas A where
  metric := F.G s
  shift := fun _ _ _=>0
  smoothMetric := F.smooth s
  smoothShift := fun _ _=>contDiffOn_const
  negative := F.negative s
  symmetric := F.symmetric s
  transitionC2 := F.transition
  metricChange := F.sameMetric s
  shiftChange := by
    intro p q x X
    exact Matrix.mulVec_zero _

theorem C30RTod5ActualSameFillingSharpFamily.nativeSharpReadsAllOriginalMetricSlots
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (s μ : ℝ) (p : B) (y : SpaceModel) :
    (F.nativeSharp s).metricAt μ p (actualFillingNativeADMRead p y)=F.G s p y := by
  rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
  change actualFillingADMShiftMatrix (F.G s p y) (fun _=>0) μ=_
  unfold actualFillingADMShiftMatrix actualRankMetric actualRankA
  have zer (i : Ix4) : actualFillingADMSpatialShift (fun _=>0) i=0 := by
    cases i using Fin.cases <;> rfl
  simp only [zer,mul_zero,div_one,one_smul]
  have rr : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
    ext i j
    simp only [rankTerm_slot,zero_mul,Matrix.zero_apply]
  rw [rr,add_zero,Matrix.transpose_one,one_mul,mul_one]

theorem C30RTod5ActualSameFillingSharpFamily.nativeSharpKeepsTheSameJointPhysicalFamily
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (J : Set ℝ)
    (joint : ∀ p i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)
      (J×ˢ(A.chart p).target)) :
    ∀ p i j,ContDiffOn ℝ ∞
      (fun z : ℝ×SpaceModel=>(F.nativeSharp z.1).metricAt 0 p (actualFillingNativeADMRead p z.2) i j)
      (J×ˢ(A.chart p).target) := by
  intro p i j
  refine (joint p i j).congr ?_
  intro z _
  exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j)
    (F.nativeSharpReadsAllOriginalMetricSlots z.1 0 p z.2)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod5ActualSameFillingSharpFamily.nativeSharpReadsAllOriginalMetricSlots
#print axioms EMClassification.Tod4.C30RTod5ActualSameFillingSharpFamily.nativeSharpKeepsTheSameJointPhysicalFamily
