import integration_tod3.SpinActualPreliftFromTrueOverlaps

/-! Near two stars assigned to the same old polar room there is no
spin obstruction to lifting their relative rotation: their coordinate
transition is literally the identity. The smooth physical prelift on
the punctured body can therefore use a canonical constant quaternion
there, and use the ordinary simply connected lift only in unchanged
intersections. No extension of the metric, Hodge star or matter across
an artificial cap point is involved. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9400000

variable {M : Type*} [TopologicalSpace M]

theorem ActualSpatialMetricAtlas.actual_two_restrictions_of_one_native_chart_have_identity_rotation_on_the_same_physical_gram
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    {p q x : M} (hp : x ∈ (A.chart p).source) (hq : x ∈ (A.chart q).source)
    (same : A.chart p =ᶠ[𝓝 x] A.chart q) :
    let y := A.chart p x
    let F := A.transition p q
    actualSpatialJacobian F y = 1 ∧
      A.chart q x = y ∧ o.sign q (A.chart q x) = o.sign p y ∧
      A.metric q (A.chart q x) = A.metric p y := by
  intro y F
  have eq : A.chart q x = y := same.self_of_nhds.symm
  have yh : y ∈ (A.chart p).target := (A.chart p).map_source hp
  have bt : Tendsto (A.chart p).symm (𝓝 y) (𝓝 x) := by
    have h := (A.chart p).symm.continuousAt yh
    have back : (A.chart p).symm y=x := (A.chart p).left_inv hp
    simpa only [ContinuousAt,back] using h
  have E : F =ᶠ[𝓝 y] (id : SpaceModel → SpaceModel) := by
    filter_upwards [same.comp_tendsto bt,(A.chart p).open_target.eventually_mem yh] with z eqz hz
    exact eqz.symm.trans ((A.chart p).right_inv hz)
  have I : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
    ext i j
    rw [actual_spatial_transfer_axis]
    change (if j=i then (1:ℝ) else 0)=_
    simp [Matrix.one_apply,eq_comm]
  have J : actualSpatialJacobian F y = 1 := by
    rw [actualSpatialJacobian,E.fderiv_eq,fderiv_id,I]
  refine ⟨J,eq,?_,?_⟩
  · have s := o.signChange p q x ⟨hp,hq⟩
    change o.sign p y*(actualSpatialJacobian F y).det =
      o.sign q (A.chart q x)*|(actualSpatialJacobian F y).det| at s
    simpa only [J,Matrix.det_one,abs_one,mul_one] using s.symm
  · have g := A.metricTransition p q x ⟨hp,hq⟩
    change A.metric p y=actualNativeSpatialMetricPull (A.metric q) F y at g
    rw [actualNativeSpatialMetricPull,E.fderiv_eq,E.eq_of_nhds,fderiv_id,I,
      Matrix.transpose_one,one_mul,mul_one] at g
    rw [eq]
    exact g.symm

theorem ActualSpatialMetricAtlas.actual_the_native_signed_prelift_uses_constant_one_on_coinciding_polar_rooms_and_only_real_lifts_elsewhere
    (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
    (unit : ∀ p x, x ∈ (A.chart p).target → o.sign p x * o.sign p x = 1)
    (sym : ∀ p x, x ∈ (A.chart p).target → ∀ i j, A.metric p x i j = A.metric p x j i)
    (pos : ∀ p x, x ∈ (A.chart p).target → ∀ v : Tangent, v ≠ 0 → 0 < spinPhysicalQuadratic (A.metric p x) v)
    (diff : ∀ p q, ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (polar : M → M → Prop)
    (same : ∀ p q, polar p q → ∀ x, x ∈ (A.chart p).source → x ∈ (A.chart q).source →
      A.chart p =ᶠ[𝓝 x] A.chart q)
    (good : ∀ p q, ¬ polar p q → Nonempty (A.spinOverlap p q) → SimplyConnectedSpace (A.spinOverlap p q)) :
    ∃ F : ActualC30RMarkedSpinPrelift A,
      (∀ p y, F.coframe p y = actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)) ∧
      (∀ p q, polar p q → ∀ x, F.lift p q x = actualSpinQOne) := by
  classical
  let P := fun p y => actualPhysicalOrientedSpinCoframe (o.sign p y) (A.metric p y)
  have Q1 : nativeSpinQNorm actualSpinQOne = 1 := by
    simp [nativeSpinQNorm,actualSpinQOne,dot]
  have avail (p q : M) : ∃ L : SpaceModel → NativeSpinQuaternion,
      ContDiffOn ℝ ∞ (fun w => (L w).1) (A.spinOverlap p q) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun w => (L w).2 i) (A.spinOverlap p q)) ∧
      (∀ w ∈ (A.spinOverlap p q : Set SpaceModel), nativeSpinQNorm (L w) = 1 ∧
        P q (A.transition p q w) * actualSpatialJacobian (A.transition p q) w =
          nativeSpinQMatrix (L w) * P p w) ∧
      (polar p q → ∀ w, L w = actualSpinQOne) := by
    by_cases h : polar p q
    · refine ⟨fun _ => actualSpinQOne,contDiffOn_const,fun _ => contDiffOn_const,?_,fun _ _ => rfl⟩
      intro w hw
      let x := (A.chart p).symm w
      have hp : x ∈ (A.chart p).source := (A.chart p).map_target hw.1
      have hq : x ∈ (A.chart q).source := hw.2
      obtain ⟨J,coordinate,hand,gram⟩ :=
        A.actual_two_restrictions_of_one_native_chart_have_identity_rotation_on_the_same_physical_gram
          o hp hq (same p q h x hp hq)
      have py : A.chart p x = w := (A.chart p).right_inv hw.1
      have qy : A.transition p q w = A.chart q x := rfl
      rw [py] at J hand gram
      refine ⟨Q1,?_⟩
      change P q (A.transition p q w) * actualSpatialJacobian (A.transition p q) w =
        nativeSpinQMatrix actualSpinQOne * P p w
      rw [J,qy,actual_native_quaternion_matrix_one,mul_one,one_mul]
      change actualPhysicalOrientedSpinCoframe (o.sign q (A.chart q x)) (A.metric q (A.chart q x)) =
        actualPhysicalOrientedSpinCoframe (o.sign p w) (A.metric p w)
      rw [hand,gram]
    · by_cases n : Nonempty (A.spinOverlap p q)
      · letI : SimplyConnectedSpace (A.spinOverlap p q) := good p q h n
        obtain ⟨L,s,v,f⟩ := A.actual_signed_lift_on_real_simply_connected_overlap o unit sym pos diff p q
          (Classical.choice n)
        exact ⟨L,s,v,f,fun hh => (h hh).elim⟩
      · exact ⟨fun _ => actualSpinQOne,contDiffOn_const,fun _ => contDiffOn_const,
          fun w hw => (n ⟨⟨w,hw⟩⟩).elim,fun _ _ => rfl⟩
  choose L scalar vector reads fixed using avail
  let T := fun p q x => L p q (A.chart p x)
  have fromChart (p q x : M) (hp : x ∈ (A.chart p).source) (hq : x ∈ (A.chart q).source) :
      A.chart p x ∈ (A.spinOverlap p q : Set SpaceModel) := by
    refine ⟨(A.chart p).map_source hp,?_⟩
    change (A.chart p).symm (A.chart p x) ∈ (A.chart q).source
    rwa [(A.chart p).left_inv hp]
  have smoothP (p : M) (i j : Ix3) :
      ContDiffOn ℝ ∞ (fun y => P p y i j) (A.chart p).target := by
    intro y hy
    have D₀ (i j : Ix3) : ContDiffAt ℝ ∞ (fun w => actualSpinFrameOrientation (o.sign p w) i j) y := by
      have C : ContDiffAt ℝ ∞ (fun _ : SpaceModel => actualSpinFrameOrientation (o.sign p y) i j) y :=
        contDiffAt_const
      exact C.congr_of_eventuallyEq ((o.signLocal p y hy).mono
        (fun z hz => congrArg (fun s : ℝ => actualSpinFrameOrientation s i j) hz))
    have D₁ (i j : Ix3) : ContDiffAt ℝ ∞ (fun w => actualSpinCoframe (A.metric p w) i j) y :=
      ((actual_native_spin_frames_smooth _ _ (A.metricSmooth p) (sym p) (pos p)).1 i j y hy).contDiffAt
        ((A.chart p).open_target.mem_nhds hy)
    exact (actual_spin_real_matrix_product_smooth _ _ y D₀ D₁ i j).contDiffWithinAt
  let F : ActualC30RMarkedSpinPrelift A := {
    coframe := P
    coframeMetric := fun p y hy => (actual_same_metric_oriented_frame_pair _ (unit p y hy) _
      (sym p y hy) (pos p y hy)).2.2.1
    coframeSmooth := smoothP
    lift := T
    unit := fun p q x hp hq => (reads p q (A.chart p x) (fromChart p q x hp hq)).1
    physical := fun p q x hp hq => by
      have R := (reads p q (A.chart p x) (fromChart p q x hp hq)).2
      rw [A.transition_reads hp] at R
      exact R
    smoothScalar := fun p q => (scalar p q).congr (fun y hy => by
      change (L p q (A.chart p ((A.chart p).symm y))).1 = (L p q y).1
      rw [(A.chart p).right_inv hy.1])
    smoothVector := fun p q i => (vector p q i).congr (fun y hy => by
      change (L p q (A.chart p ((A.chart p).symm y))).2 i = (L p q y).2 i
      rw [(A.chart p).right_inv hy.1]) }
  exact ⟨F,fun _ _ => rfl,fun p q h x => fixed p q h (A.chart p x)⟩

#print axioms ActualSpatialMetricAtlas.actual_two_restrictions_of_one_native_chart_have_identity_rotation_on_the_same_physical_gram
#print axioms ActualSpatialMetricAtlas.actual_the_native_signed_prelift_uses_constant_one_on_coinciding_polar_rooms_and_only_real_lifts_elsewhere
end
end EMClassification.Tod3.SpinClifford