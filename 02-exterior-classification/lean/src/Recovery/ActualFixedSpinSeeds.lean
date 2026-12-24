import integration_tod3.RecoveryActualParallelCoframeBook
import integration_tod3.RecoveryActualSpinBaseAlignment

/-! Local parallel spinors on different finite regions are read from
one fixed physical spin atlas. The same unit local solution can be
aligned at one fixed base point without changing any transition. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Manifold Topology ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]

structure ActualFixedPhysicalSpinFrames where
  metric : M→SpatialCov2
  smoothMetric : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>metric p y i j) (extChartAt CutModel p).target
  symMetric : ∀ p y,y∈(extChartAt CutModel p).target→∀ i j,metric p y i j=metric p y j i
  posMetric : ∀ p y,y∈(extChartAt CutModel p).target→
    ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (metric p y) v
  lift : M→M→M→NativeSpinQuaternion
  liftUnit : ∀ p q x,x∈(extChartAt CutModel p).source→x∈(extChartAt CutModel q).source→
    nativeSpinQNorm (lift p q x)=1
  liftPhysical : ∀ p q x,x∈(extChartAt CutModel p).source→x∈(extChartAt CutModel q).source→
    actualSpinCoframe (metric q (extChartAt CutModel q x))*
      actualSpatialTransferMatrix (fderiv ℝ (trueSpatialChartChange p q) (extChartAt CutModel p x))=
      nativeSpinQMatrix (lift p q x)*actualSpinCoframe (metric p (extChartAt CutModel p x))

def actualSpinSeedTarget (D : Set M) (p : M) : Set SpaceModel :=
  (extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D

omit [IsManifold CutModel 1 M] in
theorem actual_spin_seed_target_open (D : Set M) (O : IsOpen D) (p : M) :
    IsOpen (actualSpinSeedTarget D p) :=
  (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) O

structure ActualFixedParallelSeed (A : ActualFixedPhysicalSpinFrames (M:=M))
    (D : Set M) where
  spinor : M→SpaceModel→Spin
  smooth : ∀ p i,ContDiffOn ℝ ∞ (fun y=>spinor p y i) (actualSpinSeedTarget D p)
  unit : ∀ p y,y∈actualSpinSeedTarget D p→sqSpin (spinor p y)=1
  par : ∀ p y,y∈actualSpinSeedTarget D p→∀ i,actualNativeSpinCov (A.metric p) i (spinor p) y=0
  transition : ∀ p q x,x∈D→x∈(extChartAt CutModel p).source→x∈(extChartAt CutModel q).source→
    spinor q (extChartAt CutModel q x)=nativeSpinQAction (A.lift p q x) (spinor p (extChartAt CutModel p x))

def ActualFixedParallelSeed.toBook {A : ActualFixedPhysicalSpinFrames (M:=M)} {D : Set M}
    (Z : ActualFixedParallelSeed A D) : ActualParallelPhysicalSpinBook D where
  metric := A.metric
  spinor := Z.spinor
  smoothMetric := fun p i j=>(A.smoothMetric p i j).mono inter_subset_left
  symMetric := fun p y hy=>A.symMetric p y hy.1
  posMetric := fun p y hy=>A.posMetric p y hy.1
  smoothSpinor := Z.smooth
  parallel := Z.par
  normalized := Z.unit
  physicalTransition := fun p q x hd hp hq=>⟨A.lift p q x,A.liftUnit p q x hp hq,
    Z.transition p q x hd hp hq,A.liftPhysical p q x hp hq⟩

omit [IsManifold CutModel 1 M] in
theorem actual_physical_spin_seed_chart_read (D : Set M) (p x : M)
    (hx : x∈D) (hs : x∈(extChartAt CutModel p).source) :
    extChartAt CutModel p x∈actualSpinSeedTarget D p := by
  let e := extChartAt CutModel p
  exact ⟨e.map_source hs,by change e.symm (e x)∈D; rwa [e.left_inv hs]⟩

def ActualFixedParallelSeed.alignAtBase {A : ActualFixedPhysicalSpinFrames (M:=M)} {D : Set M}
    (Z : ActualFixedParallelSeed A D) (O : IsOpen D) (b : M) (hb : b∈D) :
    {Y : ActualFixedParallelSeed A D // Y.spinor b (extChartAt CutModel b b)=nativeSpinReference} := by
  let a := Z.spinor b (extChartAt CutModel b b)
  have U : sqSpin a=1 := Z.unit b _ (actual_physical_spin_seed_chart_read D b b hb (mem_extChartAt_source b))
  let w := fun p x=>actualSpinAlignReference a (Z.spinor p x)
  refine ⟨{ spinor := w
            smooth := fun p i=>actual_spin_alignment_smooth a (Z.spinor p)
              (actualSpinSeedTarget D p) (Z.smooth p) i
            unit := ?_
            par := ?_
            transition := ?_ },actual_spin_align_ref_at_base a U⟩
  · intro p y hy
    change sqSpin (actualSpinAlignReference a (Z.spinor p y))=1
    rw [actual_spin_align_reference_norm,U,Z.unit p y hy,one_mul]
  · intro p y hy i
    exact actual_spin_align_preserves_parallel (A.metric p) (Z.spinor p) a y
      (fun j=>((Z.smooth p j y hy).contDiffAt
        ((actual_spin_seed_target_open D O p).mem_nhds hy)).differentiableAt (by simp)) i (Z.par p y hy i)
  · intro p q x hx hp hq
    change actualSpinAlignReference a (Z.spinor q (extChartAt CutModel q x))=
      nativeSpinQAction (A.lift p q x) (actualSpinAlignReference a (Z.spinor p (extChartAt CutModel p x)))
    rw [Z.transition p q x hx hp hq,actual_spin_align_commutes_with_native_transition]

#print axioms ActualFixedParallelSeed.toBook
#print axioms actual_physical_spin_seed_chart_read
#print axioms ActualFixedParallelSeed.alignAtBase
end
end EMClassification.Tod3.Recovery
