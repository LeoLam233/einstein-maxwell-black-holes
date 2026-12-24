import TOD6_OTHER_END_ACTUAL_THE_GENERATOR_ON_AN_ACTUAL_ORIGINAL_HORIZON_ORBIT_IS_AN_IDENTIFIED_NONZERO_MULTIPLE_OF_THIS_VERY_AFFINE_GRAPH_NORMAL_AT_EVERY_MOVING_BASE
import TOD6_HORIZON_GENERATOR_NORMALIZED_RADICAL_GLUE
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
/-- Future true orbits through the *same original event* have one
positive physical tangent direction there. No injectivity of the
phase-to-spacetime projection or chosen frame is assumed. -/
theorem ClassificationInput.other_end_actual_any_two_genuine_future_horizon_velocities_at_the_same_visible_event_are_on_the_same_positive_physical_line
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (hp:p∈H.HplusClosed)
    (hI:p∈chronoFuture H.g H.timeDirection H.saturatedEnd) (k l:TVec p)
    (hK:H.g p k k=0) (hL:H.g p l l=0)
    (hk:H.g p k (H.timeDirection p)<0) (hl:H.g p l (H.timeDirection p)<0)
    (c d:ℝ→M) (hc:c 0=p) (hd:d 0=p) (hcC:ContinuousAt c 0) (hdC:ContinuousAt d 0)
    (hcH:∀ᶠ t:ℝ in 𝓝 0,c t∈H.HplusClosed) (hdH:∀ᶠ t:ℝ in 𝓝 0,d t∈H.HplusClosed)
    (hDc:HasDerivAt (fun t:ℝ => (extChartAt STModel p) (c t)) (chartForward p p k) 0)
    (hDd:HasDerivAt (fun t:ℝ => (extChartAt STModel p) (d t)) (chartForward p p l) 0) :
    (∃ a:ℝ,0<a ∧ k=a • l) ∧ ∀ W:TVec p,H.g p l W≠0 →
      horizonObserverNormalize (H.g p) k W=horizonObserverNormalize (H.g p) l W := by
  obtain ⟨V,_,_,⟨D⟩,hZ⟩:=H.original_future_horizon_box_and_zero hp hI
  have hD:=D.original_horizon_physical_rigidity_of_its_own_zero_box hZ
  let e:=extChartAt STModel p
  let o:=e p
  let X:=fun x:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b x,x)
  have hX : X 0=0 := by
    change (fluxBoxFrame 1 (by norm_num)) (D.b 0,0)=0
    rw [D.center]
    exact (fluxBoxFrame 1 (by norm_num)).map_zero
  have he : e p=o+D.L (X 0) := by rw [hX,D.L.map_zero,add_zero]
  have hR : X 0∈ball (0:SpaceTimeModel) D.R := hX.symm ▸ mem_ball_self D.radius_pos
  obtain ⟨r,hr,hSc⟩:=D.other_end_actual_original_physical_horizon_orbit_velocity_has_a_nonzero_scale_against_the_same_affine_defining_normal hD
  have hpt:=hSc 0 (mem_ball_self hr) p (mem_extChartAt_source p) he hR
  obtain ⟨u,hu,hu₁,_⟩:=hpt k hK hk.ne c hc hcC hcH hDc
  obtain ⟨v,hv,hv₁,_⟩:=hpt l hL hl.ne d hd hdC hdH hDd
  let a:=u/v
  have hAff : D.L.symm (chartForward p p k)=a • D.L.symm (chartForward p p l) := by
    rw [hu₁,hv₁,smul_smul,show a*v=u from div_mul_cancel₀ _ hv]
  have hRead : chartForward p p k=chartForward p p (a • l) := by
    have h:=congrArg D.L hAff
    rw [D.L.apply_symm_apply,map_smul,D.L.apply_symm_apply] at h
    rw [map_smul];exact h
  have hEq : k=a • l := ((chartBackward_forward p p (mem_extChartAt_source p) k).symm.trans
    (congrArg (chartBackward p p) hRead)).trans (chartBackward_forward p p (mem_extChartAt_source p) _)
  have ha : 0<a := by
    by_contra! hn
    have hNon:=mul_nonneg_of_nonpos_of_nonpos hn hl.le
    have h := hk
    rw [hEq,map_smul,smul_apply,smul_eq_mul] at h
    exact (not_lt_of_ge hNon) h
  refine ⟨⟨a,ha,hEq⟩,?_⟩
  intro W hW
  rw [hEq]
  exact horizon_observer_normalized_same_radical (H.g p) l W a ha.ne' hW

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_any_two_genuine_future_horizon_velocities_at_the_same_visible_event_are_on_the_same_positive_physical_line
