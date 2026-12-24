import integration_tod3.SpinActualMarkedPreliftCorrection
import integration_tod3.SpinActualFullSignedOverlapLift

/-! An actual good native atlas produces all the initial marked spin
lifts. No pointwise lift data remain in the input: the only topological
input here is simple connectivity of the actual nonempty overlaps. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M : Type*} [TopologicalSpace M]

theorem ActualSpatialMetricAtlas.actual_oriented_prelift_from_true_good_overlaps
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (good : ∀ p q,Nonempty (A.spinOverlap p q) → SimplyConnectedSpace (A.spinOverlap p q)) :
    ∃ F : ActualC30RMarkedSpinPrelift A,∀ p y,
      F.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y) := by
  classical
  have avail (p q : M) : ∃ L : SpaceModel→NativeSpinQuaternion,
      ContDiffOn ℝ ∞ (fun w=>(L w).1) (A.spinOverlap p q) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w=>(L w).2 i) (A.spinOverlap p q)) ∧
      ∀ w∈(A.spinOverlap p q : Set SpaceModel),nativeSpinQNorm (L w)=1 ∧
        actualPhysicalOrientedSpinCoframe (o.sign q (A.transition p q w)) (A.metric q (A.transition p q w))*
          actualSpatialJacobian (A.transition p q) w=
        nativeSpinQMatrix (L w)*actualPhysicalOrientedSpinCoframe (o.sign p w) (A.metric p w) := by
    by_cases h : Nonempty (A.spinOverlap p q)
    · let _ : SimplyConnectedSpace (A.spinOverlap p q) := good p q h
      exact A.actual_signed_lift_on_real_simply_connected_overlap o unit sym pos diff p q (Classical.choice h)
    · exact ⟨fun _=>actualSpinQOne,contDiffOn_const,fun _=>contDiffOn_const,
        fun w hw=>(h ⟨⟨w,hw⟩⟩).elim⟩
  choose L scalar vector reads using avail
  let P := fun p y=>actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)
  let T := fun p q x=>L p q (A.chart p x)
  have fromChart (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
      A.chart p x∈(A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨(A.chart p).map_source hp,?_⟩
    change (A.chart p).symm (A.chart p x)∈(A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have smoothP (p : M) (i j : Ix3) :
      ContDiffOn ℝ ∞ (fun y=>P p y i j) (A.chart p).target := by
    intro y hy
    have D₀ (i j : Ix3) : ContDiffAt ℝ ∞ (fun w=>actualSpinFrameOrientation (o.sign p w) i j) y := by
      have C : ContDiffAt ℝ ∞ (fun _ : SpaceModel=>actualSpinFrameOrientation (o.sign p y) i j) y :=
        contDiffAt_const
      exact C.congr_of_eventuallyEq ((o.signLocal p y hy).mono
        (fun z hz=>congrArg (fun s : ℝ=>actualSpinFrameOrientation s i j) hz))
    have D₁ (i j : Ix3) : ContDiffAt ℝ ∞ (fun w=>actualSpinCoframe (A.metric p w) i j) y :=
      ((actual_native_spin_frames_smooth _ _ (A.metricSmooth p) (sym p) (pos p)).1 i j y hy).contDiffAt
        ((A.chart p).open_target.mem_nhds hy)
    exact (actual_spin_real_matrix_product_smooth _ _ y D₀ D₁ i j).contDiffWithinAt
  let F : ActualC30RMarkedSpinPrelift A := {
    coframe := P
    coframeMetric := fun p y hy=>(actual_same_metric_oriented_frame_pair _ (unit p y hy) _
      (sym p y hy) (pos p y hy)).2.2.1
    coframeSmooth := smoothP
    lift := T
    unit := fun p q x hp hq=>(reads p q (A.chart p x) (fromChart p q x hp hq)).1
    physical := fun p q x hp hq=>by
      have R := (reads p q (A.chart p x) (fromChart p q x hp hq)).2
      rw [A.transition_reads hp] at R
      exact R
    smoothScalar := fun p q=>(scalar p q).congr (fun y hy=>by
      change (L p q (A.chart p ((A.chart p).symm y))).1=(L p q y).1
      rw [(A.chart p).right_inv hy.1])
    smoothVector := fun p q i=>(vector p q i).congr (fun y hy=>by
      change (L p q (A.chart p ((A.chart p).symm y))).2 i=(L p q y).2 i
      rw [(A.chart p).right_inv hy.1]) }
  exact ⟨F,fun _ _=>rfl⟩

#print axioms ActualSpatialMetricAtlas.actual_oriented_prelift_from_true_good_overlaps
end
end EMClassification.Tod3.SpinClifford
