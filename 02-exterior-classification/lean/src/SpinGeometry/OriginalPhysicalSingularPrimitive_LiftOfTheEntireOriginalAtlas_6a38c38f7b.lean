import C30RSeatSpin.OriginalPhysicalSignedTransitionsHaveConstantSignAgainstAnyTrueOverlapPath
import integration_tod3.SpinActualFullSignedOverlapLift
import integration_tod3.SpinActualMarkedPhysicalFibre

/-! Smoothness comes from the same corrected primitive, not from
independent choices of a lift on each overlap. On a genuine small
coordinate ball any comparison lift differs by one constant sign,
proved by taking the true physical straight path to its center. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Convexity Tod4 PairedGeometry RestHarmonic
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M]
variable {A : ActualSpatialMetricAtlas M} {o : RestActualSpatialClosedOrientedTwo A}
variable {P : ActualOriginalPhysicalSingularSpinChoices A o}
variable {a : NativeChain M 1→ₗ[ZMod 2]ZMod 2}

private def originalTrueChartStraightPath (x y : SpaceModel) : C(NativeSimplex 1,SpaceModel) :=
  ⟨fun t=>t.weights 0 • x+t.weights 1 • y,
    ((StdSimplex.continuous_weights_apply ℝ 0).smul continuous_const).add
      ((StdSimplex.continuous_weights_apply ℝ 1).smul continuous_const)⟩

private theorem originalTrueChartStraightPath_inside
    {B : Set SpaceModel} (h : Convex ℝ B) {x y : SpaceModel} (hx : x∈B) (hy : y∈B)
    (t : NativeSimplex 1) :
    originalTrueChartStraightPath x y t∈B := by
  have s := t.total_of_fintype
  rw [Fin.sum_univ_two] at s
  exact h hx hy (t.weights_nonneg 0) (t.weights_nonneg 1) s

private theorem originalTrueChartStraightPath_zero (x y : SpaceModel) :
    originalTrueChartStraightPath x y (StdSimplex.single 0)=x := by
  change (StdSimplex.single (R:=ℝ) (0 : Fin 2)).weights 0 • x+
    (StdSimplex.single (R:=ℝ) (0 : Fin 2)).weights 1 • y=x
  simp [StdSimplex.single,Finsupp.single_apply]

private theorem originalTrueChartStraightPath_one (x y : SpaceModel) :
    originalTrueChartStraightPath x y (StdSimplex.single 1)=y := by
  change (StdSimplex.single (R:=ℝ) (1 : Fin 2)).weights 0 • x+
    (StdSimplex.single (R:=ℝ) (1 : Fin 2)).weights 1 • y=y
  simp [StdSimplex.single,Finsupp.single_apply]

theorem the_original_corrected_signed_transition_is_smooth_on_every_genuine_small_physical_overlap
    (C : ActualOriginalChartCorrectedVertexData P a) (p q : M)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    let K (y : SpaceModel) := ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift C p q ((A.chart p).symm y)
    ContDiffOn ℝ ∞ (fun y=>(K y).1) (A.spinOverlap p q) ∧
      ∀i,ContDiffOn ℝ ∞ (fun y=>(K y).2 i) (A.spinOverlap p q) := by
  intro K
  have localDiff (x : SpaceModel) (hx : x∈(A.spinOverlap p q : Set SpaceModel)) :
      ContDiffAt ℝ ∞ (fun y=>(K y).1) x ∧ ∀i,ContDiffAt ℝ ∞ (fun y=>(K y).2 i) x := by
    obtain ⟨ε,hε,sub⟩:=Metric.mem_nhds_iff.mp ((A.spinOverlap p q).isOpen.mem_nhds hx)
    let W : TopologicalSpace.Opens SpaceModel := ⟨Metric.ball x ε,Metric.isOpen_ball⟩
    have hxW : x∈(W : Set SpaceModel) := Metric.mem_ball_self hε
    have Wsub : (W : Set SpaceModel)⊆A.spinOverlap p q := sub
    letI : ContractibleSpace W := (convex_ball x ε).contractibleSpace ⟨x,hxW⟩
    letI : SimplyConnectedSpace W := inferInstance
    let R := A.signedSpinRotation o p q
    obtain ⟨RS,Rdata⟩:=A.actual_signed_frame_smooth_overlap_rotation o unit sym pos diff p q
    obtain ⟨L,Ls,Lv,Lr⟩:=actual_spin_SO3_smooth_lift_extends_in_its_real_domain W ⟨x,hxW⟩ R
      (fun i j=>(RS i j).mono Wsub) (fun y hy=>⟨(Rdata y (Wsub hy)).1,(Rdata y (Wsub hy)).2.1⟩)
    have LC : ContinuousOn L W := Ls.continuousOn.prodMk (continuousOn_pi.mpr fun i=>(Lv i).continuousOn)
    have Psource (y : SpaceModel) (hy : y∈(W : Set SpaceModel)) :
        (A.chart p).symm y∈(A.chart p).source := (A.chart p).map_target (Wsub hy).1
    have Qsource (y : SpaceModel) (hy : y∈(W : Set SpaceModel)) :
        (A.chart p).symm y∈(A.chart q).source := (Wsub hy).2
    have read (y : SpaceModel) (hy : y∈(W : Set SpaceModel)) : A.chart p ((A.chart p).symm y)=y :=
      (A.chart p).right_inv (Wsub hy).1
    let d := actualNativeRelativeSpinSign (L x) (K x)
    have signOne (y : SpaceModel) (hy : y∈(W : Set SpaceModel)) :
        d=actualNativeRelativeSpinSign (L y) (K y) := by
      let γ := originalTrueChartStraightPath x y
      have mid (t : NativeSimplex 1) : γ t∈(W : Set SpaceModel) :=
        originalTrueChartStraightPath_inside (convex_ball x ε) hxW hy t
      let raw (t : NativeSimplex 1) := (A.chart p).symm (γ t)
      have rc : Continuous raw := by
        apply continuousOn_univ.mp
        exact (A.chart p).symm.continuousOn.comp γ.continuous.continuousOn
          (fun t _=>(Wsub (mid t)).1)
      let ep : C(NativeSimplex 1,(A.chart p).source) :=
        ⟨fun t=>⟨raw t,Psource _ (mid t)⟩,rc.subtype_mk _⟩
      let eq : C(NativeSimplex 1,(A.chart q).source) :=
        ⟨fun t=>⟨raw t,Qsource _ (mid t)⟩,rc.subtype_mk _⟩
      let pathL : C(NativeSimplex 1,NativeSpinQuaternion) :=
        ⟨fun t=>L (γ t),continuousOn_univ.mp (LC.comp γ.continuous.continuousOn (fun t _=>mid t))⟩
      have e := original_pointwise_spin_transition_has_constant_relative_sign_along_each_actual_overlap_path
        C p q unit sym pos ep eq (ContinuousMap.ext fun _=>rfl) pathL
        (fun t=>(Lr _ (mid t)).1) (fun t=>by
          change nativeSpinQMatrix (L (γ t))=A.signedSpinRotation o p q (A.chart p (raw t))
          change nativeSpinQMatrix (L (γ t))=R (A.chart p ((A.chart p).symm (γ t)))
          rw [read _ (mid t)]
          exact (Lr _ (mid t)).2)
      change actualNativeRelativeSpinSign (L (γ (StdSimplex.single 0))) (K (γ (StdSimplex.single 0)))=
        actualNativeRelativeSpinSign (L (γ (StdSimplex.single 1))) (K (γ (StdSimplex.single 1))) at e
      dsimp only [γ] at e
      rw [originalTrueChartStraightPath_zero,originalTrueChartStraightPath_one] at e
      exact e
    have smoothMatch (y : SpaceModel) (hy : y∈(W : Set SpaceModel)) :
        K y=actualSpinLiftSign d (L y) := by
      have H := ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_physical C p q _
        (Psource y hy) (Qsource y hy) unit sym pos
      change nativeSpinQNorm (K y)=1 ∧ nativeSpinQMatrix (K y)=R (A.chart p ((A.chart p).symm y)) at H
      rw [read y hy] at H
      have same := (actual_native_relative_spin_sign_reads (L y) (K y) (Lr y hy).1 H.1 ((Lr y hy).2.trans H.2.symm)).2
      rw [←signOne y hy] at same
      calc
        K y=actualSpinLiftSign (d+d) (K y) := by rw [actual_native_double_sign_vanishes]; simp [actualSpinLiftSign]
        _=actualSpinLiftSign d (actualSpinLiftSign d (K y)) := (actual_spin_lift_sign_add _ _ _).symm
        _=_ := congrArg (actualSpinLiftSign d) same
    have mem : (W : Set SpaceModel)∈𝓝 x := W.isOpen.mem_nhds hxW
    have germ : K=ᶠ[𝓝 x](fun y=>actualSpinLiftSign d (L y)) := by
      filter_upwards [mem] with y hy
      exact smoothMatch y hy
    have S : ContDiffAt ℝ ∞ (fun y=>(L y).1) x := Ls.contDiffAt mem
    have V (i : Ix3) : ContDiffAt ℝ ∞ (fun y=>(L y).2 i) x := (Lv i).contDiffAt mem
    constructor
    · apply ContDiffAt.congr_of_eventuallyEq _ (germ.mono fun _ h=>congrArg Prod.fst h)
      by_cases hd : d=0
      · simpa [actualSpinLiftSign,hd] using S
      · simpa [actualSpinLiftSign,hd] using S.neg
    · intro i
      apply ContDiffAt.congr_of_eventuallyEq _ (germ.mono fun _ h=>congrArg (fun k : NativeSpinQuaternion=>k.2 i) h)
      by_cases hd : d=0
      · simpa [actualSpinLiftSign,hd] using V i
      · simpa [actualSpinLiftSign,hd] using (V i).neg
  exact ⟨fun y hy=>(localDiff y hy).1.contDiffWithinAt,
    fun i y hy=>((localDiff y hy).2 i).contDiffWithinAt⟩

theorem the_actual_original_singular_spin_primitive_gives_one_smooth_marked_lift_of_the_entire_original_physical_frame_atlas
    (P : ActualOriginalPhysicalSingularSpinChoices A o)
    (a : NativeChain M 1→ₗ[ZMod 2]ZMod 2)
    (paid : a.comp (nativeDel2 M)=P.originalSingularSpinObstruction)
    (connected : ∀p,SimplyConnectedSpace (A.chart p).source)
    (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
    (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
    (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ∃ S : ActualC30RMarkedSpinLift A,
      ∀ p y,S.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y) := by
  obtain ⟨C⟩:=actual_one_true_singular_spin_primitive_corrects_the_vertices_of_every_original_simply_connected_measuring_chart
    P a paid connected unit sym pos diff
  let F (p : M) (y : SpaceModel) := actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)
  have smoothCoframe (p : M) (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>F p y i j) (A.chart p).target := by
    intro x hx
    have diagD (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>actualSpinFrameOrientation (o.sign p y) a b) x := by
      have h : ContDiffAt ℝ ∞ (fun _ : SpaceModel=>actualSpinFrameOrientation (o.sign p x) a b) x :=
        contDiffAt_const
      exact h.congr_of_eventuallyEq ((o.signLocal p x hx).mono
        (fun y hy=>congrArg (fun r : ℝ=>actualSpinFrameOrientation r a b) hy))
    have Cj (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>actualSpinCoframe (A.metric p y) a b) x :=
      ((actual_native_spin_frames_smooth _ _ (A.metricSmooth p) (sym p) (pos p)).1 a b x hx).contDiffAt
        ((A.chart p).open_target.mem_nhds hx)
    exact (actual_spin_real_matrix_product_smooth (fun y=>actualSpinFrameOrientation (o.sign p y))
        (fun y=>actualSpinCoframe (A.metric p y)) x diagD Cj i j).contDiffWithinAt
  let L := ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift C
  have Lread (p q x : M) (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :=
    ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_physical C p q x hp hq unit sym pos
  have Lsmooth (p q : M) := the_original_corrected_signed_transition_is_smooth_on_every_genuine_small_physical_overlap
    C p q unit sym pos diff
  refine ⟨{
    coframe := F
    coframeMetric := fun p y hy=>(actual_same_metric_oriented_frame_pair _ (unit p y hy) _
      (sym p y hy) (pos p y hy)).2.2.1
    coframeSmooth := smoothCoframe
    lift := L
    unit := fun p q x hp hq=>(Lread p q x hp hq).1
    identity := fun p x hp=>ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_identity C p x hp
    reverse := fun p q x _ _=>ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_reverse C p q x
    cocycle := fun p q r x _ hq _=>ActualOriginalChartCorrectedVertexData.originalSignedPointwiseLift_cocycle C p q r x hq
    physical := ?_
    smoothScalar := fun p q=>(Lsmooth p q).1
    smoothVector := fun p q i=>(Lsmooth p q).2 i
  },fun p y=>rfl⟩
  intro p q x hp hq
  have h : A.chart p x∈(A.spinOverlap p q : Set SpaceModel) :=
    ⟨(A.chart p).map_source hp,by
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rw [(A.chart p).left_inv hp]
      exact hq⟩
  have row := ((A.actual_signed_frame_smooth_overlap_rotation o unit sym pos diff p q).2 _ h).2.2
  rw [A.transition_reads hp,←(Lread p q x hp hq).2] at row
  exact row

#print axioms the_original_corrected_signed_transition_is_smooth_on_every_genuine_small_physical_overlap
#print axioms the_actual_original_singular_spin_primitive_gives_one_smooth_marked_lift_of_the_entire_original_physical_frame_atlas
end
end EMClassification.Tod3.SpinClifford
