import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

/-! The original nonstationary lower source uses the time
partial of the same full-jet flux. It is smooth on any true
admissible open jet set, with no extra derivative of the graph. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

def actualGraphFullJetTimeAxis : ActualGraphFullJet := (0,1,0)

theorem actualGraph_full_jet_time_partial_reads_same_frozen_column
    (G : Cov2) (i : Ix4) (j : ActualGraphFullJet)
    (D : DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) j) :
    actualGraphVerticalFrozenJetTimeSource G i j=
      (fderiv ℝ (actualGraphVerticalFrozenJetFlux G i) j) actualGraphFullJetTimeAxis := by
  let e := fun t : ℝ=>(j.1,t,j.2.2)
  have h : HasDerivAt e actualGraphFullJetTimeAxis j.2.1 :=
    (hasDerivAt_const j.2.1 j.1).prodMk ((hasDerivAt_id j.2.1).prodMk (hasDerivAt_const j.2.1 j.2.2))
  have J : e j.2.1=j := by
    rcases j with ⟨x,t,p⟩
    rfl
  have D' : HasFDerivAt (actualGraphVerticalFrozenJetFlux G i)
      (fderiv ℝ (actualGraphVerticalFrozenJetFlux G i) j) (e j.2.1) :=
    J.symm ▸ D.hasFDerivAt
  have h' := D'.comp_hasDerivAt j.2.1 h
  have v := congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1) h'.hasFDerivAt.fderiv
  unfold actualGraphVerticalFrozenJetTimeSource
  change (fderiv ℝ (actualGraphVerticalFrozenJetFlux G i ∘ e) j.2.1) 1=_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using v

theorem actualGraph_real_regraph_time_source_smooth_on_actual_open_jet
    (G : Cov2) (O : Opens ActualGraphFullJet)
    (F : ∀ i,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O) :
    ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) O := by
  let v := actualGraphFullJetTimeAxis
  let K := fun (i : Ix4) j=>(fderiv ℝ (actualGraphVerticalFrozenJetFlux G i) j) v
  have h (i : Ix4) : ContDiffOn ℝ ∞ (K i) O :=
    ((F i).fderiv_of_isOpen O.isOpen (m:=∞) (by simp)).clm_apply contDiffOn_const
  have h' (i : Ix4) : ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetTimeSource G i) O := by
    refine (h i).congr ?_
    intro j J
    exact actualGraph_full_jet_time_partial_reads_same_frozen_column G i j
      (((F i).contDiffAt (O.isOpen.mem_nhds J)).differentiableAt (by simp))
  have a (i : Ix3) : ContDiffOn ℝ ∞ (fun j : ActualGraphFullJet=>j.2.2 i) O :=
    ((show SpaceModel →L[ℝ] ℝ from PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have m (i : Ix3) : ContDiffOn ℝ ∞ (fun j=>actualGraphVerticalFrozenJetTimeSource G i.succ j*j.2.2 i) O :=
    (h' i.succ).mul (a i)
  unfold actualGraphVerticalOriginalLowerSource
  simpa only [Fin.sum_univ_three] using ((((m 0).add (m 1)).add (m 2)).sub (h' 0))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_full_jet_time_partial_reads_same_frozen_column
#print axioms EMClassification.Tod4.actualGraph_real_regraph_time_source_smooth_on_actual_open_jet
