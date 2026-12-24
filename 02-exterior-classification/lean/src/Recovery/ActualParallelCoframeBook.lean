import integration_tod3.RecoveryActualParallelCoframeClosed
import integration_tod3.RecoveryActualSpinCoframeOverlap
import integration_tod3.RecoveryActualSpatialGlobalPrimitive

/-! A spinor's actual transition acts by the Spin(3) lifts of the real
metric frames. The closed coframe from that spinor therefore lives on
one actual spatial manifold and can be integrated from its original
simply connected open section. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Manifold Topology ContDiff BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]

def trueSpatialChartChange (p q : M) : SpaceModel→SpaceModel :=
  fun y=>extChartAt CutModel q ((extChartAt CutModel p).symm y)

/-- This is local data for a spinor already glued on the physical spin
bundle. Its transition is necessarily a lift of the actual metric
rotation. Nothing here certifies the existence of that spinor. -/
structure ActualParallelPhysicalSpinBook (D : Set M) where
  metric : M→SpatialCov2
  spinor : M→SpaceModel→Spin
  smoothMetric : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>metric p y i j)
    ((extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D)
  symMetric : ∀ p y,y∈(extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D→
    ∀ i j,metric p y i j=metric p y j i
  posMetric : ∀ p y,y∈(extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D→
    ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (metric p y) v
  smoothSpinor : ∀ p i,ContDiffOn ℝ ∞ (fun y=>spinor p y i)
    ((extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D)
  parallel : ∀ p y,y∈(extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D→
    ∀ i,actualNativeSpinCov (metric p) i (spinor p) y=0
  normalized : ∀ p y,y∈(extChartAt CutModel p).target ∩ (extChartAt CutModel p).symm ⁻¹' D→
    sqSpin (spinor p y)=1
  physicalTransition : ∀ p q x,x∈D→x∈(extChartAt CutModel p).source→
    x∈(extChartAt CutModel q).source→
    ∃ s : NativeSpinQuaternion,nativeSpinQNorm s=1 ∧
      spinor q (extChartAt CutModel q x)=nativeSpinQAction s (spinor p (extChartAt CutModel p x)) ∧
      actualSpinCoframe (metric q (extChartAt CutModel q x))*
        actualSpatialTransferMatrix (fderiv ℝ (trueSpatialChartChange p q) (extChartAt CutModel p x))=
        nativeSpinQMatrix s*actualSpinCoframe (metric p (extChartAt CutModel p x))

theorem trueSpatialChartChange_differential
    (p q x : M) (hp : x∈(extChartAt CutModel p).source)
    (hq : x∈(extChartAt CutModel q).source) :
    (fderiv ℝ (trueSpatialChartChange p q) (extChartAt CutModel p x)).comp
      (mfderiv CutModel (𝓘(ℝ,SpaceModel)) (extChartAt CutModel p) x)=
    mfderiv CutModel (𝓘(ℝ,SpaceModel)) (extChartAt CutModel q) x := by
  let p' := extChartAt CutModel p
  let q' := extChartAt CutModel q
  have H := mdifferentiableAt_extChartAt (I:=CutModel) (x:=p)
    (show x∈(chartAt SpaceModel p).source by simpa only [extChartAt_source] using hp)
  have Hq := mdifferentiableAt_extChartAt (I:=CutModel) (x:=q)
    (show x∈(chartAt SpaceModel q).source by simpa only [extChartAt_source] using hq)
  have S := mdifferentiableWithinAt_extChartAt_symm (I:=CutModel) (x:=p) (p'.map_source hp)
  rw [show Set.range CutModel=Set.univ by simp [CutModel],
    mdifferentiableWithinAt_univ] at S
  have Hd : MDifferentiableAt CutModel (𝓘(ℝ,SpaceModel)) q' (p'.symm (p' x)) := by
    rw [p'.left_inv hp]
    exact Hq
  have Dc : MDifferentiableAt (𝓘(ℝ,SpaceModel)) (𝓘(ℝ,SpaceModel))
      (trueSpatialChartChange p q) (p' x) := Hd.comp (p' x) S
  have C := (mdifferentiableAt_iff_differentiableAt.mp Dc).hasFDerivAt
  have E : (trueSpatialChartChange p q) ∘ p'=ᶠ[𝓝 x] q' := by
    have mem : ∀ᶠ y in 𝓝 x,y∈p'.source := (isOpen_extChartAt_source p).mem_nhds hp
    exact mem.mono (fun y hy=>by change q' (p'.symm (p' y))=q' y; rw [p'.left_inv hy])
  have T := C.hasMFDerivAt.comp x H.hasMFDerivAt
  exact (T.congr_of_eventuallyEq E.symm).mfderiv.symm

def ActualParallelPhysicalSpinBook.writtenCoframe {D : Set M}
    (A : ActualParallelPhysicalSpinBook D) (p : M) (y : SpaceModel) : SpinRealMatrix :=
  actualNativeParallelSpinCoframe (A.metric p) (A.spinor p) y

def ActualParallelPhysicalSpinBook.readRow {D : Set M}
    (A : ActualParallelPhysicalSpinBook D) (p x : M) (a : Ix3) : TangentSpace CutModel x→L[ℝ]ℝ :=
  (actualNativeSpatialRow (A.writtenCoframe p (extChartAt CutModel p x)) a).comp
    (mfderiv CutModel (𝓘(ℝ,SpaceModel)) (extChartAt CutModel p) x)

def ActualParallelPhysicalSpinBook.coframe {D : Set M}
    (A : ActualParallelPhysicalSpinBook D) (a : Ix3) (x : M) : TangentSpace CutModel x→L[ℝ]ℝ :=
  A.readRow x x a

theorem ActualParallelPhysicalSpinBook.sameReadRow {D : Set M}
    (A : ActualParallelPhysicalSpinBook D) (p q x : M) (hx : x∈D)
    (hp : x∈(extChartAt CutModel p).source) (hq : x∈(extChartAt CutModel q).source) (a : Ix3) :
    A.readRow p x a=A.readRow q x a := by
  let F := trueSpatialChartChange p q
  let y := extChartAt CutModel p x
  let z := extChartAt CutModel q x
  let J := fderiv ℝ F y
  obtain ⟨s,hs,hu,hFrame⟩ := A.physicalTransition p q x hx hp hq
  have Q : (actualNativeSpatialRow (A.writtenCoframe q z) a).comp J=
      actualNativeSpatialRow (A.writtenCoframe p y) a := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply,actualNativeSpatialRow,sum_apply,smul_apply,smul_eq_mul]
    change (∑ i : Ix3,A.writtenCoframe q z a i * J w i)=
      (∑ j : Ix3,A.writtenCoframe p y a j * w j)
    exact actual_native_spin_encoded_coframe_row_pulls
      (actualSpinCoframe (A.metric q z)) (actualSpinCoframe (A.metric p y))
      s (A.spinor q z) (A.spinor p y) F y hu hs hFrame a w
  unfold ActualParallelPhysicalSpinBook.readRow
  change (actualNativeSpatialRow (A.writtenCoframe p y) a).comp
      (mfderiv CutModel (𝓘(ℝ,SpaceModel)) (extChartAt CutModel p) x)=_
  let Bp : TangentSpace CutModel x→L[ℝ]SpaceModel :=
    mfderiv CutModel (𝓘(ℝ,SpaceModel)) (extChartAt CutModel p) x
  let Bq : TangentSpace CutModel x→L[ℝ]SpaceModel :=
    mfderiv CutModel (𝓘(ℝ,SpaceModel)) (extChartAt CutModel q) x
  have E : J.comp Bp=Bq := trueSpatialChartChange_differential p q x hp hq
  change (actualNativeSpatialRow (A.writtenCoframe p y) a).comp Bp=
    (actualNativeSpatialRow (A.writtenCoframe q z) a).comp Bq
  rw [←Q,←E]
  rfl

theorem ActualParallelPhysicalSpinBook.coframe_primitive {D : Set M}
    (OD : IsOpen D) [LocallyPathConnectedSpace D] [SimplyConnectedSpace D]
    (b : D) (A : ActualParallelPhysicalSpinBook D) :
    ∃ f : Ix3→M→ℝ,∀ x∈D,∀ a,HasMFDerivAt CutModel RModel (f a) x (A.coframe a x) := by
  classical
  have localP (a : Ix3) := actualSpatialGlobalPrimitive_of_local D OD b (A.coframe a)
    (fun x hx=>by
      let p := extChartAt CutModel x
      let U := p.target ∩ p.symm ⁻¹' D
      have O : IsOpen U :=
        (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) OD
      have hxs : x∈p.source := mem_extChartAt_source x
      have hu : p x∈U := ⟨p.map_source hxs,by
        change p.symm (p x)∈D
        rwa [p.left_inv hxs]⟩
      obtain ⟨r,hr,sub,f,hf⟩ := actual_native_parallel_spin_coframe_local_primitives
        U O (A.metric x) (A.spinor x) (A.smoothMetric x) (A.symMetric x) (A.posMetric x)
        (A.smoothSpinor x) (A.parallel x) (p x) hu
      let V := p.source ∩ p ⁻¹' Metric.ball (p x) r
      have Vo : IsOpen V := (continuousOn_extChartAt x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) Metric.isOpen_ball
      have VD : V⊆D := by
        intro y hy
        have h := (sub hy.2).2
        change p.symm (p y)∈D at h
        rwa [p.left_inv hy.1] at h
      refine ⟨V,Vo,⟨hxs,Metric.mem_ball_self hr⟩,VD,fun y=>f a (p y),?_⟩
      intro y hy
      have D := mdifferentiableAt_extChartAt (I:=CutModel) (x:=x)
        (show y∈(chartAt SpaceModel x).source by simpa only [p,extChartAt_source] using hy.1)
      have H := (hf (p y) hy.2 a).hasMFDerivAt.comp y D.hasMFDerivAt
      change HasMFDerivAt CutModel RModel (fun y=>f a (p y)) y (A.readRow x y a) at H
      rw [A.sameReadRow x y y (VD hy) hy.1 (mem_extChartAt_source y) a] at H
      exact H)
  choose f hf using localP
  exact ⟨f,fun x hx a=>hf a x hx⟩

#print axioms trueSpatialChartChange_differential
#print axioms ActualParallelPhysicalSpinBook.sameReadRow
#print axioms ActualParallelPhysicalSpinBook.coframe_primitive
end
end EMClassification.Tod3.Recovery
