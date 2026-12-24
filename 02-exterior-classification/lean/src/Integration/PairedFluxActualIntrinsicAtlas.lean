import integration_tod3.PairedFluxActualSpatialSwitchOverlap
import integration_tod3.PairedFluxActualLocalCutoffStokes
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! Actual weak switched divergence is a chart-independent scalar
on the common physical Riemannian measure. A single actual chart
origin is used at each point; recharting all finite cutoff pieces
cannot alter the unweighted divergence or the tie branch. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M]

structure ActualWrittenSwitchedField (A : ActualSpatialMetricAtlas M) where
  left : M→SpaceModel→ℝ
  right : M→SpaceModel→ℝ
  E : M→SpaceModel→Tangent
  J : M→SpaceModel→Tangent
  smoothLeft : ∀ p,ContDiffOn ℝ ∞ (left p) (A.chart p).target
  smoothRight : ∀ p,ContDiffOn ℝ ∞ (right p) (A.chart p).target
  smoothE : ∀ p i,ContDiffOn ℝ ∞ (fun y=>E p y i) (A.chart p).target
  smoothJ : ∀ p i,ContDiffOn ℝ ∞ (fun y=>J p y i) (A.chart p).target
  symMetric : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y
  transitionSmooth : ∀ p q x,x∈(A.chart p).source ∩ (A.chart q).source→
    ContDiffAt ℝ 2 (A.transition p q) (A.chart p x)
  leftRead : ∀ p q x,x∈(A.chart p).source ∩ (A.chart q).source→
    left p (A.chart p x)=left q (A.chart q x)
  rightRead : ∀ p q x,x∈(A.chart p).source ∩ (A.chart q).source→
    right p (A.chart p x)=right q (A.chart q x)
  ERead : ∀ p q x,x∈(A.chart p).source ∩ (A.chart q).source→
    E p (A.chart p x)=actualNativeSpatialVectorPull (A.transition p q) (E q) (A.chart p x)
  JRead : ∀ p q x,x∈(A.chart p).source ∩ (A.chart q).source→
    J p (A.chart p x)=actualNativeSpatialVectorPull (A.transition p q) (J q) (A.chart p x)

theorem actual_spatialAtlas_local_written_overlap
    (A : ActualSpatialMetricAtlas M) (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    ∀ᶠ y in 𝓝 (A.chart p x),
      y∈(A.chart p).target ∧ (A.chart p).symm y∈(A.chart p).source∩(A.chart q).source := by
  let e := A.chart p
  let v := e x
  have vt : v∈e.target := e.map_source hx.1
  have a : ∀ᶠ y in 𝓝 v,y∈e.target := e.open_target.mem_nhds vt
  have C : ContinuousAt e.symm v := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds vt)
  have tt : e.symm v∈(A.chart q).source := by change e.symm (e x)∈_; rw [e.left_inv hx.1]; exact hx.2
  have b : ∀ᶠ y in 𝓝 v,e.symm y∈(A.chart q).source :=
    C.eventually ((A.chart q).open_source.mem_nhds tt)
  filter_upwards [a,b] with y hy hq
  exact ⟨hy,e.map_target hy,hq⟩

theorem ActualWrittenSwitchedField.actual_same_intrinsic_scalar
    {A : ActualSpatialMetricAtlas M} (W : ActualWrittenSwitchedField A)
    (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    actualNativeSwitchIntrinsicDensity (A.metric p) (W.left p) (W.right p) (W.E p) (W.J p)
        (A.chart p x)=
      actualNativeSwitchIntrinsicDensity (A.metric q) (W.left q) (W.right q) (W.E q) (W.J q)
        (A.chart q x) := by
  let v := A.chart p x
  let F := A.transition p q
  let z := F v
  have read : F v=A.chart q x := A.transition_reads hx.1
  have qp : z∈(A.chart q).target := by change F v∈_; rw [read]; exact (A.chart q).map_source hx.2
  have vp : v∈(A.chart p).target := (A.chart p).map_source hx.1
  let g := actualNativeSpatialMetricPull (A.metric q) F
  let Ep := actualNativeSpatialVectorPull F (W.E q)
  let Jp := actualNativeSpatialVectorPull F (W.J q)
  have G : ∀ᶠ y in 𝓝 v,
      y∈(A.chart p).target ∧ (A.chart p).symm y∈(A.chart p).source ∩ (A.chart q).source :=
    actual_spatialAtlas_local_written_overlap A p q x hx
  have same (y : SpaceModel) (hy : y∈(A.chart p).target) : A.chart p ((A.chart p).symm y)=y :=
    (A.chart p).right_inv hy
  have Hg : g=ᶠ[𝓝 v] A.metric p :=
    G.mono (fun y hy=>by
      have T := A.metricTransition p q ((A.chart p).symm y) hy.2
      rw [same y hy.1] at T
      exact T.symm)
  have HL : (W.left q ∘ F)=ᶠ[𝓝 v] W.left p :=
    G.mono (fun y hy=>by
      have T := W.leftRead p q ((A.chart p).symm y) hy.2
      rw [same y hy.1] at T
      exact T.symm)
  have HR : (W.right q ∘ F)=ᶠ[𝓝 v] W.right p :=
    G.mono (fun y hy=>by
      have T := W.rightRead p q ((A.chart p).symm y) hy.2
      rw [same y hy.1] at T
      exact T.symm)
  have HE : Ep=ᶠ[𝓝 v] W.E p :=
    G.mono (fun y hy=>by
      have T := W.ERead p q ((A.chart p).symm y) hy.2
      rw [same y hy.1] at T
      exact T.symm)
  have HJ : Jp=ᶠ[𝓝 v] W.J p :=
    G.mono (fun y hy=>by
      have T := W.JRead p q ((A.chart p).symm y) hy.2
      rw [same y hy.1] at T
      exact T.symm)
  have gp : 0<(g v).det := by rw [Hg.self_of_nhds]; exact A.metricPositive p v vp
  have hp : 0<(A.metric q z).det := A.metricPositive q z qp
  have V := actual_native_spatial_same_volume_density (A.metric q) F v hp.le
  have nZ : 0<actualHorizontalChartDensity g v := Real.sqrt_pos_of_pos gp
  have inv : IsUnit (actualSpatialJacobian F v).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have zz : (fderiv ℝ F v).det=0 := (actual_spatial_transfer_det (fderiv ℝ F v)).symm.trans h
    rw [zz,abs_zero,zero_mul] at V
    exact nZ.ne' V
  have qG : ∀ᶠ y in 𝓝 v,0≤(A.metric q (F y)).det := G.mono (fun y hy=>
    (A.metricPositive q _ ((A.chart q).map_source hy.2.2)).le)
  have qS : ∀ᶠ y in 𝓝 z,(A.metric q y).transpose=A.metric q y :=
    ((A.chart q).open_target.eventually_mem qp).mono (W.symMetric q)
  have gS : ∀ᶠ y in 𝓝 v,(g y).transpose=g y := (G.and Hg).mono (fun y h=>
    by rw [h.2]; exact W.symMetric p y h.1.1)
  have md (i j : Ix3) (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target) :
      DifferentiableAt ℝ (fun t=>A.metric p t i j) y :=
    ((A.metricSmooth p i j y hy).contDiffAt ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have gD (i j : Ix3) : DifferentiableAt ℝ (fun y=>g y i j) v :=
    (md i j p v vp).congr_of_eventuallyEq (Hg.mono (fun y hy=>congrFun (congrFun hy i) j))
  have eD (i : Ix3) : DifferentiableAt ℝ (fun y=>Ep y i) v :=
    (((W.smoothE p i v vp).contDiffAt ((A.chart p).open_target.mem_nhds vp)).differentiableAt
      (by simp)).congr_of_eventuallyEq (HE.mono (fun y hy=>congrFun hy i))
  have jD (i : Ix3) : DifferentiableAt ℝ (fun y=>Jp y i) v :=
    (((W.smoothJ p i v vp).contDiffAt ((A.chart p).open_target.mem_nhds vp)).differentiableAt
      (by simp)).congr_of_eventuallyEq (HJ.mono (fun y hy=>congrFun hy i))
  have cov := actual_native_switch_density_rechart (A.metric q) F v (W.transitionSmooth p q x hx) inv
    (W.left q) (W.right q) (W.E q) (W.J q)
    (((W.smoothLeft q z qp).contDiffAt ((A.chart q).open_target.mem_nhds qp)).differentiableAt (by simp))
    (((W.smoothRight q z qp).contDiffAt ((A.chart q).open_target.mem_nhds qp)).differentiableAt (by simp))
    qG hp (fun i j=>md i j q z qp) qS
    (fun i=>((W.smoothE q i z qp).contDiffAt ((A.chart q).open_target.mem_nhds qp)).differentiableAt (by simp))
    (fun i=>((W.smoothJ q i z qp).contDiffAt ((A.chart q).open_target.mem_nhds qp)).differentiableAt (by simp))
    gp gD gS eD jD
  dsimp only at cov
  rw [←mul_assoc,←V] at cov
  have E₀ := mul_left_cancel₀ nZ.ne' cov
  rw [actual_native_switched_same_chart_germ (A.metric p) g (W.left p) (W.right p)
    (W.left q ∘ F) (W.right q ∘ F) (W.E p) (W.J p) Ep Jp v Hg HL HR HE HJ,read] at E₀
  exact E₀

#print axioms actual_spatialAtlas_local_written_overlap
#print axioms ActualWrittenSwitchedField.actual_same_intrinsic_scalar
end
end EMClassification.Tod3.SwitchedFlux
