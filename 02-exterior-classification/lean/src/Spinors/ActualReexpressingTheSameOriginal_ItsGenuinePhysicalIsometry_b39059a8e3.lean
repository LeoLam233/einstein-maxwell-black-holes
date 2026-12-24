import integration_tod3.SpinActualOnePhysicalIsometryReadAtEachPointAutomaticallyPropagatesToEveryChartOfTheSameAtlas

/-! Changing the chart chosen at the compact seams does not change the
physical reflection. Its middle arrow is the same isometry in the old
atlas; in the new atlas it is preceded and followed by the actual
coordinate changes of that same metric. Thus the reflected scalar,
regularization, and volume machinery can use the very atlas of the
doubled spin bundle. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

variable {M : Type*} [TopologicalSpace M]

theorem actual_spin_two_true_chart_choices_of_one_spatial_metric_preserve_the_same_physical_reflection_with_all_native_isometry_rows
    (A B : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (forward : ∀ p q x,x∈(B.chart p).source→x∈(A.chart q).source→
      ContDiffAt ℝ ∞ (A.chart q ∘ (B.chart p).symm) (B.chart p x))
    (backward : ∀ p q x,x∈(B.chart p).source→x∈(A.chart q).source→
      ContDiffAt ℝ ∞ (B.chart p ∘ (A.chart q).symm) (A.chart q x))
    (pullToOld : ∀ p q x,x∈(B.chart p).source→x∈(A.chart q).source→
      B.metric p (B.chart p x)=actualNativeSpatialMetricPull (A.metric q)
        (A.chart q ∘ (B.chart p).symm) (B.chart p x))
    (pullToNew : ∀ p q x,x∈(B.chart p).source→x∈(A.chart q).source→
      A.metric q (A.chart q x)=actualNativeSpatialMetricPull (B.metric p)
        (B.chart p ∘ (A.chart q).symm) (A.chart q x)) :
    ActualNativeSpatialIsometry B ρ := by
  have localRead (p q x : M) (xp : x∈(B.chart p).source) (xq : ρ x∈(B.chart q).source) :
      let v := B.chart q ∘ ρ ∘ (B.chart p).symm
      ContDiffAt ℝ ∞ v (B.chart p x) ∧
      B.metric p (B.chart p x)=actualNativeSpatialMetricPull (B.metric q) v (B.chart p x) := by
    intro v
    let y := B.chart p x
    let s := A.chart x
    let t := A.chart (ρ x)
    let F := s ∘ (B.chart p).symm
    let G := t ∘ ρ ∘ s.symm
    let K := B.chart q ∘ t.symm
    have xs : x∈s.source := A.memSource x
    have xt : ρ x∈t.source := A.memSource (ρ x)
    have Fy : F y=s x := congrArg s ((B.chart p).left_inv xp)
    have Gy : G (F y)=t (ρ x) := by
      rw [Fy]
      exact congrArg (t ∘ ρ) (s.left_inv xs)
    have Sf : ContDiffAt ℝ ∞ F y := forward p x x xp xs
    have loc : s x∈A.isometryWrittenOverlap ρ x (ρ x) := by
      refine ⟨s.map_source xs,?_⟩
      change ρ (s.symm (s x))∈t.source
      rwa [s.left_inv xs]
    have Sg : ContDiffAt ℝ ∞ G (F y) := by
      rw [Fy]
      exact ((H.chartSmooth x (ρ x)) _ loc).contDiffAt
        ((A.isometryWrittenOverlap_open ρ x (ρ x)).mem_nhds loc)
    have Sk : ContDiffAt ℝ ∞ K (G (F y)) := by
      rw [Gy]
      exact backward q (ρ x) (ρ x) xq xt
    have Sgf := Sg.comp y Sf
    let N := (B.chart p).target∩(B.chart p).symm ⁻¹' (s.source∩ρ ⁻¹' t.source)
    have No : IsOpen N := (B.chart p).symm.continuousOn.isOpen_inter_preimage
      (B.chart p).open_target (s.open_source.inter (t.open_source.preimage ρ.continuous))
    have yi : y∈N := by
      refine ⟨(B.chart p).map_source xp,?_⟩
      change (B.chart p).symm (B.chart p x)∈s.source∩ρ ⁻¹' t.source
      rw [(B.chart p).left_inv xp]
      exact ⟨xs,xt⟩
    have E : v=ᶠ[𝓝 y] K∘(G∘F) :=
      (No.eventually_mem yi).mono (fun z hz=>by
        let w := (B.chart p).symm z
        have ws : w∈s.source := hz.2.1
        have wt : ρ w∈t.source := hz.2.2
        change B.chart q (ρ w)=B.chart q (t.symm (t (ρ (s.symm (s w)))))
        rw [s.left_inv ws,t.left_inv wt])
    refine ⟨(Sk.comp y Sgf).congr_of_eventuallyEq E,?_⟩
    have hF : B.metric p y=actualNativeSpatialMetricPull (A.metric x) F y := pullToOld p x x xp xs
    have hG : A.metric x (F y)=actualNativeSpatialMetricPull (A.metric (ρ x)) G (F y) := by
      rw [Fy]
      exact H.chartMetric x (ρ x) x xs xt
    have hK : A.metric (ρ x) (G (F y))=actualNativeSpatialMetricPull (B.metric q) K (G (F y)) := by
      rw [Gy]
      exact pullToNew q (ρ x) (ρ x) xq xt
    have Fd := Sf.differentiableAt (by simp)
    have Gd := Sg.differentiableAt (by simp)
    have Kd := Sk.differentiableAt (by simp)
    have Gfd := Sgf.differentiableAt (by simp)
    calc
      _=actualNativeSpatialMetricPull (A.metric x) F y := hF
      _=actualNativeSpatialMetricPull (actualNativeSpatialMetricPull (A.metric (ρ x)) G) F y := by
        let J := actualSpatialTransferMatrix (fderiv ℝ F y)
        change J.transpose*A.metric x (F y)*J=
          J.transpose*actualNativeSpatialMetricPull (A.metric (ρ x)) G (F y)*J
        rw [hG]
      _=actualNativeSpatialMetricPull (A.metric (ρ x)) (G∘F) y :=
        actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
          (A.metric (ρ x)) F G y Fd Gd
      _=actualNativeSpatialMetricPull (actualNativeSpatialMetricPull (B.metric q) K) (G∘F) y := by
        let J := actualSpatialTransferMatrix (fderiv ℝ (G∘F) y)
        change J.transpose*A.metric (ρ x) (G (F y))*J=
          J.transpose*actualNativeSpatialMetricPull (B.metric q) K (G (F y))*J
        rw [hK]
      _=actualNativeSpatialMetricPull (B.metric q) (K∘(G∘F)) y :=
        actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
          (B.metric q) (G∘F) K y Gfd Kd
      _=actualNativeSpatialMetricPull (B.metric q) v y := by
        unfold actualNativeSpatialMetricPull
        rw [E.fderiv_eq,E.eq_of_nhds]
  refine ⟨?_,fun p q x xp xq=>(localRead p q x xp xq).2⟩
  intro p q y hy
  let x := (B.chart p).symm y
  have xp : x∈(B.chart p).source := (B.chart p).map_target hy.1
  have h := (localRead p q x xp hy.2).1
  rw [show B.chart p x=y from (B.chart p).right_inv hy.1] at h
  exact h.contDiffWithinAt

#print axioms actual_spin_two_true_chart_choices_of_one_spatial_metric_preserve_the_same_physical_reflection_with_all_native_isometry_rows
end
end EMClassification.Tod3.SpinEnd
