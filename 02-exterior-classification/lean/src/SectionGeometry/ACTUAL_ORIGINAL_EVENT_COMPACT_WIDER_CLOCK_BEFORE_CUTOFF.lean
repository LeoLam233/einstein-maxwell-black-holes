import TOD4_S1_ACTUAL_SMOOTH_OBSERVER_ORIGINAL_FUTURE_NATIVE_ROOM
import TOD4_S1_ACTUAL_STRICT_DUAL_UNIFORM_ON_SHRINKING_WIDER_UNIT_CONES_R2
import TOD4_S1_ACTUAL_COMPACT_WIDENED_AUXILIARY_UNIT_CHART_SPEED_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The original physical cutoff can be chosen inside a genuine native
clock room. Its smaller ambient neighborhood lies both in the compact
auxiliary comparison buffer and strictly inside the positive cone
clock's radius, before selecting any sequence of curves. -/
theorem ClassificationInput.actualS1_original_event_has_compact_native_chart_clock_for_cutoff
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (p : M)
    (VS : ∀ j y,y∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) y)
    (F : FutureTimelike H.g H.timeDirection p (V p)) :
    let e := extChartAt STModel p
    let z := e p
    let G := coordTensor H.g p
    let w := writtenTime V p
    let A := H.originalAuxiliaryNullMetric V p
    ∃ (O : Set SpaceTimeModel) (P : Set M) (K : Set SpaceTimeModel)
      (ell : SpaceTimeModel→L[ℝ]ℝ) (ε a b : ℝ),
      IsOpen O ∧ O⊆e.target ∧ z∈O ∧
      IsOpen P ∧ p∈P ∧ P⊆e.source ∧
      IsCompact K ∧ K⊆O ∧ MapsTo e P (K∩ball z (ε/2)) ∧
      ChartCone G O (writtenTime H.timeDirection p) ∧ ChartCone G O w ∧
      (∀ y∈O,FutureTimelike H.g H.timeDirection (e.symm y) (V (e.symm y))) ∧
      ContinuousOn A O ∧
      0<a ∧ 0<b ∧ 0<ε ∧
      (∀ y∈K,∀ u : SpaceTimeModel,a*‖u‖^2≤A y u u ∧ A y u u≤b*‖u‖^2) ∧
      ∀ y∈ball z ε,∀ u,‖u‖=1→chartB G y u u≤ε→chartB G y u (w y)≤0→ε<ell u := by
  intro e z G w A
  obtain ⟨O,Oo,Z,sub,C,CV,FT,AC,AP⟩ := H.actualS1_original_future_observer_has_open_native_common_cone_room V p VS F
  let ell : SpaceTimeModel→L[ℝ]ℝ := -chartB G z (w z)
  have LP (u : SpaceTimeModel) (U : ChartCausal G w z u) : 0<ell u := by
    change 0< -(chartB G z (w z) u)
    rw [chartB_symm H.g H.lorentz p z (w z) u]
    exact neg_pos.mpr U.2
  have GC : ContinuousOn (chartB G) O := (actualChartB_smooth H.g H.g_smooth p).continuousOn.mono sub
  obtain ⟨ε,ε0,CLK⟩ := Tod4.actualS1_original_strict_conormal_uniform_on_wider_unit_cones
    G w O Oo z Z CV GC (fun _=>ell) continuousOn_const LP
  obtain ⟨r,r0,R⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Oo.mem_nhds Z)
  let K := closedBall z r
  let s := min r (ε/2)
  have s0 : 0<s := lt_min r0 (half_pos ε0)
  let P := e.source∩e⁻¹'ball z s
  have Po : IsOpen P := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have pP : p∈P := ⟨mem_extChartAt_source p,mem_ball_self s0⟩
  have E : MapsTo e P (K∩ball z (ε/2)) := by
    intro y Y
    exact ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) Y.2),
      ball_subset_ball (min_le_right _ _) Y.2⟩
  have Kc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨a,a0,b,b0,Q⟩ := Tod4.actualS1_auxiliary_positive_chart_compact_two_sided_speed A K Kc
    (AC.mono R) (fun y Y=>AP y (R Y))
  exact ⟨O,P,K,ell,ε,a,b,Oo,sub,Z,Po,pP,inter_subset_left,Kc,R,E,C,CV,FT,AC,
    a0,b0,ε0,Q,fun y Y=>(CLK y Y).2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_event_has_compact_native_chart_clock_for_cutoff
