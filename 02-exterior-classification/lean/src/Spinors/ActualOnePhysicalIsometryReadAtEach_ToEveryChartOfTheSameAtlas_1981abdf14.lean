import integration_tod3.SpinActualReflectedMetricFacts
import integration_tod3.SpinActualPhysicalTransitionChain

/-! The actual double does not need pairwise isometry hypotheses of
its metric on all possible overlaps. A legitimate isometry read in
one local physical source/target pair at each point forces it in
every chart of the same true metric atlas. The middle pair may be
one odd crossing chart or exactly corresponding two native charts.
Only the underlying spatial matrix and its derivative appear. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
    (h : SpatialCov2) (F G : SpaceModel→SpaceModel) (y : SpaceModel)
    (F' : DifferentiableAt ℝ F y) (G' : DifferentiableAt ℝ G (F y)) :
    actualNativeSpatialMetricPull (actualNativeSpatialMetricPull h G) F y=
      actualNativeSpatialMetricPull h (G ∘ F) y := by
  unfold actualNativeSpatialMetricPull
  rw [(G'.hasFDerivAt.comp y F'.hasFDerivAt).fderiv,actual_spatial_transfer_comp,Matrix.transpose_mul]
  change (actualSpatialTransferMatrix (fderiv ℝ F y)).transpose*
      ((actualSpatialTransferMatrix (fderiv ℝ G (F y))).transpose*h (G (F y))*
        actualSpatialTransferMatrix (fderiv ℝ G (F y)))*actualSpatialTransferMatrix (fderiv ℝ F y)=_
  noncomm_ring

variable {P : Type*} [TopologicalSpace P]

theorem actual_spin_one_genuine_local_reflection_pair_at_each_point_forces_the_exact_metric_isometry_in_every_actual_chart
    (A : ActualSpatialMetricAtlas P) (ρ : P≃ₜ P)
    (trans : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
      ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
    (localPair : ∀ x,∃ a b,
      x∈(A.chart a).source ∧ ρ x∈(A.chart b).source ∧
      ContDiffAt ℝ ∞ (A.chart b ∘ ρ ∘ (A.chart a).symm) (A.chart a x) ∧
      A.metric a (A.chart a x)=actualNativeSpatialMetricPull (A.metric b)
        (A.chart b ∘ ρ ∘ (A.chart a).symm) (A.chart a x)) :
    ActualNativeSpatialIsometry A ρ := by
  have W (p q x : P) (xp : x∈(A.chart p).source) (xq : ρ x∈(A.chart q).source) :
      let raw := A.chart q ∘ ρ ∘ (A.chart p).symm
      ContDiffAt ℝ ∞ raw (A.chart p x) ∧
        A.metric p (A.chart p x)=actualNativeSpatialMetricPull (A.metric q) raw (A.chart p x) := by
    obtain ⟨a,b,xa,xb,βs,H⟩ := localPair x
    intro raw
    let y := A.chart p x
    let F := A.transition p a
    let G := A.chart b ∘ ρ ∘ (A.chart a).symm
    let K := A.transition b q
    have Fy : F y=A.chart a x := A.transition_reads xp
    have Gx : G (A.chart a x)=A.chart b (ρ x) := by
      change A.chart b (ρ ((A.chart a).symm (A.chart a x)))=A.chart b (ρ x)
      rw [(A.chart a).left_inv xa]
    have Gy : G (F y)=A.chart b (ρ x) := by rw [Fy,Gx]
    have Sf : ContDiffAt ℝ ∞ F y := trans p a x xp xa
    have Sg : ContDiffAt ℝ ∞ G (F y) := Fy.symm ▸ βs
    have Sk : ContDiffAt ℝ ∞ K ((G ∘ F) y) := by
      change ContDiffAt ℝ ∞ K (G (F y))
      rw [Gy]
      exact trans b q (ρ x) xb xq
    have Sgf := Sg.comp y Sf
    let U := (A.chart p).target∩(A.chart p).symm ⁻¹' ((A.chart a).source∩ρ ⁻¹' (A.chart b).source)
    have Uo : IsOpen U := (A.chart p).symm.continuousOn.isOpen_inter_preimage
      (A.chart p).open_target ((A.chart a).open_source.inter ((A.chart b).open_source.preimage ρ.continuous))
    have yU : y∈U := by
      refine ⟨(A.chart p).map_source xp,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart a).source∩ρ ⁻¹' (A.chart b).source
      rw [(A.chart p).left_inv xp]
      exact ⟨xa,xb⟩
    have eq : raw=ᶠ[𝓝 y]K ∘ (G ∘ F) :=
      (Uo.eventually_mem yU).mono fun z hz=>by
        let w := (A.chart p).symm z
        have ha : w∈(A.chart a).source := hz.2.1
        have hb : ρ w∈(A.chart b).source := hz.2.2
        change A.chart q (ρ w)=A.chart q ((A.chart b).symm (A.chart b (ρ ((A.chart a).symm (A.chart a w)))))
        rw [(A.chart a).left_inv ha,(A.chart b).left_inv hb]
    refine ⟨(Sk.comp y Sgf).congr_of_eventuallyEq eq,?_⟩
    have hF : A.metric p y=actualNativeSpatialMetricPull (A.metric a) F y := A.metricTransition p a x ⟨xp,xa⟩
    have hG : A.metric a (F y)=actualNativeSpatialMetricPull (A.metric b) G (F y) := Fy.symm ▸ H
    have hK : A.metric b ((G ∘ F) y)=actualNativeSpatialMetricPull (A.metric q) K ((G ∘ F) y) := by
      change A.metric b (G (F y))=actualNativeSpatialMetricPull (A.metric q) K (G (F y))
      rw [Gy]
      exact A.metricTransition b q (ρ x) ⟨xb,xq⟩
    have tF : actualNativeSpatialMetricPull (A.metric a) F y=
        actualNativeSpatialMetricPull (actualNativeSpatialMetricPull (A.metric b) G) F y := by
      let J := actualSpatialTransferMatrix (fderiv ℝ F y)
      change J.transpose*A.metric a (F y)*J=
        J.transpose*actualNativeSpatialMetricPull (A.metric b) G (F y)*J
      rw [hG]
    have tK : actualNativeSpatialMetricPull (A.metric b) (G ∘ F) y=
        actualNativeSpatialMetricPull (actualNativeSpatialMetricPull (A.metric q) K) (G ∘ F) y := by
      let J := actualSpatialTransferMatrix (fderiv ℝ (G ∘ F) y)
      change J.transpose*A.metric b ((G ∘ F) y)*J=
        J.transpose*actualNativeSpatialMetricPull (A.metric q) K ((G ∘ F) y)*J
      rw [hK]
    calc
      A.metric p y=actualNativeSpatialMetricPull (A.metric a) F y := hF
      _=actualNativeSpatialMetricPull (actualNativeSpatialMetricPull (A.metric b) G) F y := tF
      _=actualNativeSpatialMetricPull (A.metric b) (G ∘ F) y :=
        actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
          (A.metric b) F G y (Sf.differentiableAt (by simp)) (Sg.differentiableAt (by simp))
      _=actualNativeSpatialMetricPull (actualNativeSpatialMetricPull (A.metric q) K) (G ∘ F) y := tK
      _=actualNativeSpatialMetricPull (A.metric q) (K ∘ (G ∘ F)) y :=
        actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
          (A.metric q) (G ∘ F) K y (Sgf.differentiableAt (by simp)) (Sk.differentiableAt (by simp))
      _=actualNativeSpatialMetricPull (A.metric q) raw y := by
        unfold actualNativeSpatialMetricPull
        rw [eq.fderiv_eq,eq.eq_of_nhds]
  refine ⟨?_,fun p q x hp hq=>(W p q x hp hq).2⟩
  intro p q y hy
  let x := (A.chart p).symm y
  have xP : x∈(A.chart p).source := (A.chart p).map_target hy.1
  have xQ : ρ x∈(A.chart q).source := hy.2
  have E : A.chart p x=y := (A.chart p).right_inv hy.1
  have H := (W p q x xP xQ).1
  rw [E] at H
  exact H.contDiffWithinAt

variable {M : Type*} [TopologicalSpace M]

theorem actual_spin_the_original_and_copy_read_the_same_local_isometry_when_their_two_real_rooms_use_one_original_coordinate
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (p q x : M)
    (xp : x∈(A.chart p).source) (rq : ρ x∈(A.chart q).source)
    (R : (A.chart q ∘ ρ ∘ (A.chart p).symm)=ᶠ[𝓝 (A.chart p x)]id)
    (same : A.metric p (A.chart p x)=A.metric q (A.chart p x)) :
    ∃ a b,
      x∈(A.chart a).source ∧ ρ x∈(A.chart b).source ∧
      ContDiffAt ℝ ∞ (A.chart b ∘ ρ ∘ (A.chart a).symm) (A.chart a x) ∧
      A.metric a (A.chart a x)=actualNativeSpatialMetricPull (A.metric b)
        (A.chart b ∘ ρ ∘ (A.chart a).symm) (A.chart a x) := by
  have J : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
    ext i j
    rw [actual_spatial_transfer_axis]
    change (if j=i then (1:ℝ) else 0)=_
    simp [Matrix.one_apply,eq_comm]
  refine ⟨p,q,xp,rq,contDiff_id.contDiffAt.congr_of_eventuallyEq R,?_⟩
  unfold actualNativeSpatialMetricPull
  rw [R.fderiv_eq,R.eq_of_nhds,fderiv_id,J,Matrix.transpose_one,one_mul,mul_one]
  exact same

#print axioms actual_spin_the_original_and_copy_read_the_same_local_isometry_when_their_two_real_rooms_use_one_original_coordinate
#print axioms actual_spin_the_same_spatial_metric_pull_by_two_genuine_local_transitions_composes_as_a_single_pull
#print axioms actual_spin_one_genuine_local_reflection_pair_at_each_point_forces_the_exact_metric_isometry_in_every_actual_chart
end
end EMClassification.Tod3.SpinEnd
