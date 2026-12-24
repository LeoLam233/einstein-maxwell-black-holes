import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_GLOBAL_GEOMETRIC_TRANSPORT
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_OPERATOR_CONTINUOUS
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- All coefficients in the native linear frame ODE need to be continuous
along the real orbit. The written generator need not even be continuous
away from the compact original sheet. The covector derivative is unchanged. -/
theorem ClassificationInput.other_end_actual_original_frame_linear_operator_is_continuous_along_the_real_generator_without_an_off_orbit_extension
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (hβ:Continuous β)
    (L:(p:M)→TVec p) (lam:(p:M)→TVec p→L[ℝ]ℝ) (j:M)
    (hL:ContinuousOn (fun t:ℝ => chartForward j (β t) (L (β t))) (β ⁻¹' (extChartAt STModel j).source))
    (hLam:ContDiffOn ℝ 1 (horizonFrameWrittenCovector lam j) (extChartAt STModel j).target) :
    ContinuousOn (H.originalHorizonFrameOperator β L lam j) (β ⁻¹' (extChartAt STModel j).source) := by
  let e:=extChartAt STModel j
  let U:=β ⁻¹' e.source
  let q:=fun t:ℝ => e (β t)
  let B:=horizonFrameWrittenCovector lam j
  let v:=fun t:ℝ => horizonFrameWrittenGenerator L j (q t)
  have hq : ContinuousOn q U := (continuousOn_extChartAt j).comp hβ.continuousOn (fun _ h => h)
  have hm : MapsTo q U e.target := fun _ h => e.map_source h
  have hv : ContinuousOn v U := hL.congr (fun t ht => horizon_frame_written_generator_physical_read L j (β t) ht)
  have hG:=((actualChartGamma_smooth H.g H.g_smooth H.lorentz j).continuousOn.comp hq hm).clm_apply hv
  have hB:=hLam.continuousOn.comp hq hm
  have hDB : ContinuousOn (fderiv ℝ B) e.target :=
    (hLam.fderiv_of_isOpen (isOpen_extChartAt_target j) (m:=0) (by norm_num)).continuousOn
  have hd:=((hDB.comp hq hm).clm_apply hv).sub (hB.clm_comp hG)
  let P:=ContinuousLinearMap.smulRightL ℝ SpaceTimeModel SpaceTimeModel
  have hP:ContinuousOn (fun _:ℝ => P) U := continuousOn_const
  exact (((hP.clm_apply hd).clm_apply hv).neg).sub hG

theorem ClassificationInput.other_end_actual_native_full_real_horizon_orbit_evolves_its_actual_physical_screen_vector_from_one_initial_value
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (hβ:Continuous β)
    (L:(p:M)→TVec p) (lam:(p:M)→TVec p→L[ℝ]ℝ) (u:SpaceTimeModel)
    (hOne:∀ t,lam (β t) (L (β t))=1)
    (hX:∀ j t,β t∈(extChartAt STModel j).source →
      HasDerivAt ((extChartAt STModel j) ∘ β) (chartForward j (β t) (L (β t))) t)
    (hRead:∀ j:M,ContinuousOn (fun t:ℝ => chartForward j (β t) (L (β t))) (β ⁻¹' (extChartAt STModel j).source))
    (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z) :
    ∃ E:ℝ→SpaceTimeModel,E 0=u ∧ ∀ t j,β t∈(extChartAt STModel j).source →
      HasDerivAt (fun s:ℝ => chartForward j (β s) (E s))
        (H.originalHorizonFrameOperator β L lam j t (chartForward j (β t) (E t))) t := by
  apply H.original_horizon_frame_global_geometric_transport β hβ L lam u hOne hX
  · intro j t ht
    exact (hLam j _ ((extChartAt STModel j).map_source ht)).differentiableAt (by norm_num)
  · intro j
    apply H.other_end_actual_original_frame_linear_operator_is_continuous_along_the_real_generator_without_an_off_orbit_extension β hβ L lam j (hRead j)
    intro z hz
    exact ((hLam j z hz).of_le (by norm_num : (1:WithTop ENat)≤∞)).contDiffWithinAt

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_frame_linear_operator_is_continuous_along_the_real_generator_without_an_off_orbit_extension
#print axioms EMClassification.ClassificationInput.other_end_actual_native_full_real_horizon_orbit_evolves_its_actual_physical_screen_vector_from_one_initial_value
