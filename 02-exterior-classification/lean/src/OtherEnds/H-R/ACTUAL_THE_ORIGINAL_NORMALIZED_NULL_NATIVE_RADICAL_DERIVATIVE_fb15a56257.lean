import TOD6_OTHER_END_ACTUAL_THE_TRUE_GLOBAL_SCREEN_FRAME_EVOLVES_FROM_ANY_PHYSICAL_INITIAL_VECTOR_USING_ONLY_THE_NORMALIZED_GENERATOR_ALONG_ITS_OWN_COMPLETE_HORIZON_ORBIT
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_ORTHONORMAL_ALL_REAL_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_INITIAL_PHYSICAL_SCREEN_EXISTS
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- True two-screen transport: the output slots are tangent to the given
physical orbit, and all four scalar constraints and the covariant
derivative are tested with the original metric and covector. -/
def ClassificationInput.OwnsCompleteOriginalScreenPairFrom
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (L:(q:M)→TVec q)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (e:Fin 2→TVec (β 0)) : Prop :=
  ∃ E:Fin 2→ℝ→SpaceTimeModel,(∀ i,E i 0=e i) ∧
    (∀ i t,lam (β t) (E i t)=0 ∧ H.g (β t) (L (β t)) (E i t)=0) ∧
    (∀ i j t,H.g (β t) (E i t) (E j t)=if i=j then 1 else 0) ∧
    ∀ i t j,β t∈(extChartAt STModel j).source →
      let v:=chartForward j (β t) (L (β t))
      let u:=fun s:ℝ => chartForward j (β s) (E i s)
      let D:=H.originalHorizonFrameOperator β L lam j t (u t)
      HasDerivAt u D t ∧ ∃ r:ℝ,
        D+chartGamma (coordTensor H.g j) (extChartAt STModel j (β t)) v (u t)=r • v

theorem ClassificationInput.other_end_actual_all_time_physical_screen_frame_from_the_original_generator_rate_and_smooth_dual
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (hβ:Continuous β) (L:(q:M)→TVec q)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,
      ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z)
    (κ P:ℝ→ℝ) (hP:∀ t:ℝ,HasDerivAt P (κ t) t)
    (hOne:∀ t:ℝ,lam (β t) (L (β t))=1) (hNull:∀ t:ℝ,H.g (β t) (L (β t)) (L (β t))=0)
    (hRad:∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
      let v:=fun u:ℝ => chartForward j (β u) (L (β u))
      HasDerivAt ((extChartAt STModel j) ∘ β) (v s) s ∧
      ∃ d:SpaceTimeModel,HasDerivAt v d s ∧
        d+chartGamma (coordTensor H.g j) (extChartAt STModel j (β s)) (v s) (v s)=κ s • v s) :
    (∃ e:Fin 2→TVec (β 0),(∀ i,lam (β 0) (e i)=0 ∧ H.g (β 0) (L (β 0)) (e i)=0) ∧
      ∀ i j,H.g (β 0) (e i) (e j)=if i=j then 1 else 0) ∧
    ∀ e:Fin 2→TVec (β 0),(∀ i,lam (β 0) (e i)=0 ∧ H.g (β 0) (L (β 0)) (e i)=0) →
      (∀ i j,H.g (β 0) (e i) (e j)=if i=j then 1 else 0) →
      H.OwnsCompleteOriginalScreenPairFrom β L lam e := by
  refine ⟨H.original_actual_initial_screen_frame_exists (β 0) (L (β 0)) (lam (β 0)) (hNull 0) (hOne 0),?_⟩
  intro e he heG
  have hA (j:M) : ContinuousOn (H.originalHorizonFrameOperator β L lam j) (β ⁻¹' (extChartAt STModel j).source) := by
    apply H.other_end_actual_original_frame_linear_operator_is_continuous_along_the_real_generator_without_an_off_orbit_extension β hβ L lam j
    · intro t ht
      obtain ⟨d,hd,_⟩:=(hRad t j ht).2
      exact hd.continuousAt.continuousWithinAt
    · intro z hz
      exact (hLam j z hz).contDiffWithinAt.of_le (by norm_num)
  obtain ⟨E,hE₀,hE,hC,hG⟩:=H.original_horizon_frame_orthonormal_all_real β hβ L lam κ P hP hOne hNull
    (fun j t ht => (hRad t j ht).1) (fun j t ht => (hRad t j ht).2)
    (fun j t ht => (hLam j _ ((extChartAt STModel j).map_source ht)).differentiableAt (by norm_num))
    hA e (fun i => (he i).1) (fun i => (he i).2) heG
  refine ⟨E,hE₀,hC,hG,?_⟩
  intro i t j hj
  refine ⟨hE i t j hj,?_⟩
  let x:=extChartAt STModel j (β t)
  let v:=chartForward j (β t) (L (β t))
  let u:=chartForward j (β t) (E i t)
  let Q:=horizonFrameWrittenCovector lam j
  let G:=coordTensor H.g j
  refine ⟨-(horizonGeneratorCovectorDerivative G Q x v u),?_⟩
  change horizonGeneratorFrameLinear G (horizonFrameWrittenGenerator L j) Q x u+
    chartGamma G x v u=_
  rw [horizon_generator_frame_linear_reads]
  unfold horizonGeneratorFrameVelocity
  rw [show horizonFrameWrittenGenerator L j x=v from horizon_frame_written_generator_physical_read L j (β t) hj,sub_add_cancel]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_all_time_physical_screen_frame_from_the_original_generator_rate_and_smooth_dual
