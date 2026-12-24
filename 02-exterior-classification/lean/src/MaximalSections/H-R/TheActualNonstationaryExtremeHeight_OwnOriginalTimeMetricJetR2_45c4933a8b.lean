import C30RTod5TheUniversalPhysicalSlopeCurrentIsSmoothInTheTrueMatrixAndConormalAndHasUniformDerivativesOnEachCompactRegularPriceBookR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ
local notation "S" => Tod5PhysicalMatrixAndGraphSlope
local notation "J" => ActualGraphFullJet

def c30rTod5FullPhysicalEventCLM:J→L[ℝ]E:=
  actualAxisRepack.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ×V))).prod
      (ContinuousLinearMap.fst ℝ V (ℝ×V)))

def c30rTod5FullPhysicalSlopeCLM:J→L[ℝ]V:=
  (ContinuousLinearMap.snd ℝ ℝ V).comp (ContinuousLinearMap.snd ℝ V (ℝ×V))

/-- The true height source is a fixed smooth function of the original
metric, its actual time derivative, and the written first slope. In
particular the coefficient control for this full source requires the
second spacetime derivative of the metric, not a scale derivative. -/
def c30rTod5MatrixCurrentTrueHeightSource (a:S×M4):ℝ:=
  (∑i:Ix3,(fderiv ℝ (c30rTod5OwnMatrixConormalCurrent i.succ) a.1 (a.2,0))*a.1.2 i) -
    fderiv ℝ (c30rTod5OwnMatrixConormalCurrent 0) a.1 (a.2,0)

theorem c30rTod5_the_universal_original_height_source_is_smooth_on_the_same_actual_matrix_conormal_room_with_any_physical_time_metric_jet :
    ContDiffOn ℝ ∞ c30rTod5MatrixCurrentTrueHeightSource (c30rTod5PhysicalSlopeCurrentRoom×ˢ(univ:Set M4)):=by
  obtain ⟨o,fc⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  let W:=c30rTod5PhysicalSlopeCurrentRoom×ˢ(univ:Set M4)
  have A(i:Ix4):ContDiffOn ℝ ∞
      (fun a:S×M4=>fderiv ℝ (c30rTod5OwnMatrixConormalCurrent i) a.1 (a.2,0)) W:=
    (((fc i).fderiv_of_isOpen o (m:=∞) (by simp)).comp contDiff_fst.contDiffOn (fun a ha=>ha.1)).clm_apply
      ((contDiff_snd.prodMk contDiff_const).contDiffOn)
  have sl(i:Ix3):ContDiffOn ℝ ∞ (fun a:S×M4=>a.1.2 i) W:=
    ((show V→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).contDiff.comp
      (contDiff_snd.comp contDiff_fst)).contDiffOn
  exact (ContDiffOn.sum (fun i _=>(A i.succ).mul (sl i))).sub (A 0)

theorem c30rTod5_the_original_height_source_has_a_uniform_first_derivative_price_on_one_compact_matrix_time_jet_and_conormal_book
    (K:Set S)(Kc:IsCompact K)(KU:K⊆c30rTod5PhysicalSlopeCurrentRoom)(A:Set M4)(Ac:IsCompact A):
    ∃B≥0,∀z∈K×ˢA,‖fderiv ℝ c30rTod5MatrixCurrentTrueHeightSource z‖≤B:=by
  obtain ⟨o,_⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have s:=c30rTod5_the_universal_original_height_source_is_smooth_on_the_same_actual_matrix_conormal_room_with_any_physical_time_metric_jet
  have h:ContinuousOn (fun z=>‖fderiv ℝ c30rTod5MatrixCurrentTrueHeightSource z‖) (K×ˢA):=
    ((s.fderiv_of_isOpen (o.prod isOpen_univ) (m:=∞) (by simp)).continuousOn.norm).mono
      (fun _ hz=>⟨KU hz.1,mem_univ _⟩)
  obtain ⟨B,b⟩:=(Kc.prod Ac).bddAbove_image h
  exact ⟨max 0 B,le_max_left _ _,fun z hz=>(b (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

theorem c30rTod5_the_actual_tilted_graph_flux_and_true_height_source_are_those_of_its_very_same_physical_metric_and_written_time_jet
    (G:Cov2)(q:J)(gD:DifferentiableAt ℝ G (actualGraphNativeFullJetEvent q))
    (pos:(G (actualGraphNativeFullJetEvent q),q.2.2)∈c30rTod5PhysicalSlopeCurrentRoom):
    let S₀:=fun a:J=>(G (actualGraphNativeFullJetEvent a),a.2.2)
    let V₀:=fderiv ℝ G (actualGraphNativeFullJetEvent q) (eAxis 0)
    (∀i:Ix4,actualGraphVerticalFrozenJetFlux G i q=c30rTod5OwnMatrixConormalCurrent i (S₀ q)) ∧
    actualGraphVerticalOriginalLowerSource G q=c30rTod5MatrixCurrentTrueHeightSource (S₀ q,V₀):=by
  intro S₀ V₀
  let L:=c30rTod5FullPhysicalEventCLM
  let Q:=c30rTod5FullPhysicalSlopeCLM
  have same(i:Ix4)(a:J):actualGraphVerticalFrozenJetFlux G i a=c30rTod5OwnMatrixConormalCurrent i (S₀ a):=rfl
  have d:HasFDerivAt S₀ (((fderiv ℝ G (actualGraphNativeFullJetEvent q)).comp L).prod Q) q:=
    (gD.hasFDerivAt.comp q L.hasFDerivAt).prodMk Q.hasFDerivAt
  obtain ⟨o,s⟩:=c30rTod5_the_same_actual_matrix_slope_current_is_jointly_smooth_on_its_full_physical_pressure_room
  have Lt:L actualGraphFullJetTimeAxis=eAxis 0:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have Qt:Q actualGraphFullJetTimeAxis=0:=rfl
  have time(i:Ix4):
      actualGraphVerticalFrozenJetTimeSource G i q=
        fderiv ℝ (c30rTod5OwnMatrixConormalCurrent i) (S₀ q) (V₀,0):=by
    have f:HasFDerivAt (actualGraphVerticalFrozenJetFlux G i)
        ((fderiv ℝ (c30rTod5OwnMatrixConormalCurrent i) (S₀ q)).comp
          (((fderiv ℝ G (actualGraphNativeFullJetEvent q)).comp L).prod Q)) q:=
      by
        rw [show actualGraphVerticalFrozenJetFlux G i=(c30rTod5OwnMatrixConormalCurrent i)∘S₀ from funext (same i)]
        have m:S₀ q∈c30rTod5PhysicalSlopeCurrentRoom:=pos
        have f₀:DifferentiableAt ℝ (c30rTod5OwnMatrixConormalCurrent i) (S₀ q):=
          ((s i).contDiffAt (o.mem_nhds m)).differentiableAt (by simp)
        exact f₀.hasFDerivAt.comp q d
    have h:=actualGraph_full_jet_time_partial_reads_same_frozen_column G i q f.differentiableAt
    rw [h,f.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply,Lt,Qt]
  refine ⟨fun i=>same i q,?_⟩
  unfold actualGraphVerticalOriginalLowerSource c30rTod5MatrixCurrentTrueHeightSource
  rw [time 0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [time i.succ]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_tilted_graph_flux_and_true_height_source_are_those_of_its_very_same_physical_metric_and_written_time_jet
#print axioms EMClassification.Tod4.c30rTod5_the_original_height_source_has_a_uniform_first_derivative_price_on_one_compact_matrix_time_jet_and_conormal_book
