import TOD6_OTHER_END_ACTUAL_THE_NATIVE_CLOSED_RADIAL_FLIGHT_READS_EVERY_SCALED_TRUE_EXPONENTIAL_POSITION_AND_TRANSPORTED_GENERATOR_IN_THE_IDENTICAL_ORIGINAL_AFFINE_BOX
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4 ClassificationInput
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- Transfer the *physical* frame's covariant derivative in the same
original chart to the normalized affine room in which its radial
Jacobi geodesic is solved; no affine-frame ODE is supplied. -/
theorem ClassificationInput.other_end_actual_original_frame_clock_and_radical_covariant_law_are_read_exactly_in_the_selected_affine_horizon_room
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (γ:ℝ→M) (E:(s:ℝ)→TVec (γ s)) (k:TVec (γ 0)) (d:SpaceTimeModel) (κ:ℝ)
    (hp:γ 0∈(extChartAt STModel p).source) :
    let e:=extChartAt STModel p
    let G₀:=coordTensor H.g p
    let G:=nullFluxBoxMetric G₀ o L
    let v:=chartForward p (γ 0) k
    let B:=fun s:ℝ => chartForward p (γ s) (E s)
    let X:=fun s:ℝ => L.symm (e (γ s)-o)
    let Y:=fun s:ℝ => L.symm (B s)
    HasDerivAt (fun s:ℝ => e (γ s)) v 0 →
    HasDerivAt B d 0 → d+chartGamma G₀ (e (γ 0)) v (B 0)=κ • v →
    HasDerivAt X (L.symm v) 0 ∧ HasDerivAt Y (L.symm d) 0 ∧
      L.symm d+chartGamma G (X 0) (L.symm v) (Y 0)=κ • L.symm v := by
  dsimp only
  intro hX hE hLaw
  let e:=extChartAt STModel p
  let G₀:=coordTensor H.g p
  let x:=L.symm (e (γ 0)-o)
  let v:=chartForward p (γ 0) k
  let u:=chartForward p (γ 0) (E 0)
  have hx : o+L x=e (γ 0) := by
    change o+L (L.symm (e (γ 0)-o))=_
    rw [L.apply_symm_apply,add_comm o,sub_add_cancel]
  have ht : o+L x∈e.target := hx.symm ▸ e.map_source hp
  have hΓ:=horizon_affine_metric_connection_slots G₀ o x L (coordTensor_symm H.g H.lorentz p)
    (chartB_symm H.g H.lorentz p _) (actualMetricJetAt H.g H.g_smooth p _ ht)
    (actualWritten_lorentz_det_negative H.g H.lorentz p ht)
    (H.actual_horizon_affine_connection_and_jet p o L ht).2 (L.symm v) (L.symm u)
  have hDx : HasDerivAt (fun s:ℝ => e (γ s)-o) v 0 := hX.sub_const o
  refine ⟨L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hDx,
    L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hE,?_⟩
  change L.symm d+chartGamma (nullFluxBoxMetric G₀ o L) x (L.symm v) (L.symm u)=κ • L.symm v
  apply L.injective
  rw [map_add,L.apply_symm_apply,hΓ,hx,L.apply_symm_apply,L.apply_symm_apply,map_smul,L.apply_symm_apply]
  exact hLaw

/-- Every s in the true chart, not just the centre or first jets, maps
back to its own given physical screen phase. -/
theorem other_end_actual_normalized_moving_frame_launch_returns_its_own_two_physical_screen_vectors
    (p:M) (o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (q:M) (hq:q∈(extChartAt STModel p).source) (U V:TVec q) (a b:ℝ) :
    let e:=extChartAt STModel p
    let x:=L.symm (e q-o)
    let u:=L.symm (chartForward p q U)
    let v:=L.symm (chartForward p q V)
    phaseOut p (horizonActualAffinePhase o L (x,a • u+b • v))=(q,a • U+b • V) := by
  dsimp only
  have hh : horizonActualAffinePhase o L (L.symm ((extChartAt STModel p) q-o),
        a • L.symm (chartForward p q U)+b • L.symm (chartForward p q V))=phaseIn p (q,a • U+b • V) := by
    apply Prod.ext
    · change o+L (L.symm ((extChartAt STModel p) q-o))=(extChartAt STModel p) q
      rw [L.apply_symm_apply,add_comm o,sub_add_cancel]
    · change L (a • L.symm (chartForward p q U)+b • L.symm (chartForward p q V))=chartForward p q (a • U+b • V)
      simp only [map_add,map_smul,L.apply_symm_apply]
  rw [hh]
  exact phaseOut_in p hq

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_frame_clock_and_radical_covariant_law_are_read_exactly_in_the_selected_affine_horizon_room
#print axioms EMClassification.other_end_actual_normalized_moving_frame_launch_returns_its_own_two_physical_screen_vectors
