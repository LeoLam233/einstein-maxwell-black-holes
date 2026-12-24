import TOD4_GRAPH_APPENDIX_ACTUAL_TRUE_CHAIN_TESTED_ROW_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_NONDIVERGENCE_DENSITY
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! The precise, signed nondivergence source of Appendix A.
The leading matrix is literally F_p at the same original jet,
and the lower terms are the true x/z derivatives of that flux. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphJetLeadingMatrix (F : Ix3→ActualGraphFullJet→ℝ) (J : SpaceModel→ActualGraphFullJet)
    (x : SpaceModel) (i j : Ix3) : ℝ :=
  fderiv ℝ (F i) (J x) (0,0,endUnitAxis j)

def actualGraphJetNondivergenceSource
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (J : SpaceModel→ActualGraphFullJet) (V : Ix3→SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  G (J x)-
  ∑ i : Ix3,(fderiv ℝ (F i) (J x) (endUnitAxis i,0,0)+V i x*fderiv ℝ (F i) (J x) (0,1,0))

theorem actualGraph_same_nonlinear_original_nondivergence_equation
    (Ω : Opens SpaceModel) (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (J : SpaceModel→ActualGraphFullJet) (V : Ix3→SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ)
    (f : ∀ i,ContinuousOn (F i ∘ J) Ω) (g : ContinuousOn (G∘J) Ω)
    (qI : ∀ i,IntegrableOn (actualGraphNonlinearRowDerivative (F i) J V W i) Ω volume)
    (gI : IntegrableOn (G∘J) Ω volume)
    (chain : ∀ i,TestedWeakDerivative volume Ω (endUnitAxis i) (F i ∘ J)
      (actualGraphNonlinearRowDerivative (F i) J V W i))
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (J y)) (G∘J) φ x)=0) :
    ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Ω,
      actualNewtonMatrixContraction (actualGraphJetLeadingMatrix F J) (fun x i j=>W i j x) x=
        actualGraphJetNondivergenceSource F G J V x := by
  have z := actualGraph_original_weak_flux_same_divergence_density Ω
    (fun i=>F i∘J) (fun i=>actualGraphNonlinearRowDerivative (F i) J V W i)
    (G∘J) f g qI gI chain weak
  filter_upwards [z] with x hx
  simp only [actualGraphNonlinearRowDerivative,Finset.sum_add_distrib,Function.comp_apply] at hx
  unfold actualNewtonMatrixContraction actualGraphJetLeadingMatrix actualGraphJetNondivergenceSource
  rw [Finset.sum_add_distrib]
  linarith only [hx]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_nonlinear_original_nondivergence_equation
