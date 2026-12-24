import TOD4_GRAPH_APPENDIX_ACTUAL_LINEARIZED_SAME_ORIGINAL_F_P_R3

/-! The differentiated original flux retains one fewer order of
ordinary local regularity, exactly the derivative of the old
jet. On each smaller box the new leading derivative is the
same F_p. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_full_jet_local_regular
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (u : SpaceModel→ℝ) (k : WithTop ENat)
    (uC : ContDiffOn ℝ (k+1) u Ω) :
    ContDiffOn ℝ k (actualGraphFullJetDisplay u) Ω := by
  have D : ContDiffOn ℝ k (fderiv ℝ u) Ω := uC.fderiv_of_isOpen hΩ le_rfl
  have U : ContDiffOn ℝ k u Ω := uC.of_le (by exact self_le_add_right k 1)
  exact contDiffOn_id.prodMk (U.prodMk (actualGraphWrittenDualCLM.contDiff.comp_contDiffOn D))

theorem actualGraph_same_linearized_flux_local_regular
    (Ω : Set SpaceModel) (hΩ : IsOpen Ω) (B : Set ActualGraphFullJet) (hB : IsOpen B)
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (k : WithTop ENat)
    (uC : ContDiffOn ℝ (k+1) u Ω) (fC : ContDiffOn ℝ (k+1) F B)
    (T : MapsTo (actualGraphFullJetDisplay u) Ω B) (i : Ix3) :
    ContDiffOn ℝ k (actualGraphLinearizedFlux F u i) ((fun J : ActualGraphFullJet=>J.1)⁻¹' Ω) := by
  let π := fun J : ActualGraphFullJet=>J.1
  let y := fun J : ActualGraphFullJet=>(endUnitAxis i,J.2.1,J.2.2)
  let O := π⁻¹' Ω
  have df := fC.fderiv_of_isOpen hB (m:=k) le_rfl
  have a := df.comp (actualGraph_full_jet_local_regular Ω hΩ u k uC) T
  have b : ContDiffOn ℝ k π O := contDiff_fst.contDiffOn
  have d : ContDiffOn ℝ k ((fderiv ℝ F)∘(actualGraphFullJetDisplay u)∘π) O :=
    a.comp b (fun _ H=>H)
  have Y : ContDiffOn ℝ k y O := (contDiff_const.prodMk contDiff_snd).contDiffOn
  exact d.clm_apply Y

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_full_jet_local_regular
#print axioms EMClassification.Tod4.actualGraph_same_linearized_flux_local_regular
