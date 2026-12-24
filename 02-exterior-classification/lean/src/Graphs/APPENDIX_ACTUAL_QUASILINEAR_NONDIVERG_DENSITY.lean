import TOD4_GRAPH_APPENDIX_ACTUAL_NONDIVERGENCE_DENSITY
import TOD4_GRAPH_APPENDIX_ACTUAL_TRUE_CHAIN_TESTED_ROW_R2
import TOD4_SCHAUDER_ACTUAL_HOLDER_MATRIX_CONTRACTION_R2

/-! The nonlinear physical graph has the same scalar
nondivergence equation, with partial x-derivatives taken
while u and p are held fixed. No second differentiated graph
field or independent zeroth-order source is introduced. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphQuasilinearPrincipal
    (F : Ix3→ActualGraphFullJet→ℝ) (J : SpaceModel→ActualGraphFullJet)
    (x : SpaceModel) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>fderiv ℝ (F i) (J x) (0,0,endUnitAxis j)

def actualGraphQuasilinearSource
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (J : SpaceModel→ActualGraphFullJet) (V : Ix3→SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  G (J x) - ∑ i : Ix3,(fderiv ℝ (F i) (J x) (endUnitAxis i,0,0)+
    V i x*fderiv ℝ (F i) (J x) (0,1,0))

theorem actualGraph_actual_quasilinear_source_contracts
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (J : SpaceModel→ActualGraphFullJet) (V : Ix3→SpaceModel→ℝ)
    (W : Ix3→Ix3→SpaceModel→ℝ) (x : SpaceModel)
    (eq : (∑ i : Ix3,actualGraphNonlinearRowDerivative (F i) J V W i x)=G (J x)) :
    actualNewtonMatrixContraction (actualGraphQuasilinearPrincipal F J) (fun y i j=>W i j y) x=
      actualGraphQuasilinearSource F G J V x := by
  have E : (∑ i : Ix3,actualGraphNonlinearRowDerivative (F i) J V W i x)=
    (∑ i : Ix3,(fderiv ℝ (F i) (J x) (endUnitAxis i,0,0)+
      V i x*fderiv ℝ (F i) (J x) (0,1,0)))+
    actualNewtonMatrixContraction (actualGraphQuasilinearPrincipal F J) (fun y i j=>W i j y) x := by
    unfold actualGraphNonlinearRowDerivative actualNewtonMatrixContraction actualGraphQuasilinearPrincipal
    exact Finset.sum_add_distrib
  rw [E] at eq
  unfold actualGraphQuasilinearSource
  linarith only [eq]

theorem actualGraph_actual_quasilinear_weak_nonderiv_density
    (Ω : Opens SpaceModel) (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ) :
    let J := actualGraphFullJetDisplay u
    let V := fun j x=>fderiv ℝ u x (endUnitAxis j)
    let S := fun i x=>actualGraphNonlinearRowDerivative (F i) J V W i x
    (∀ i,ContinuousOn (F i∘J) Ω)→ContinuousOn (G∘J) Ω→
    (∀ i,IntegrableOn (S i) Ω volume)→IntegrableOn (G∘J) Ω volume→
    (∀ i,TestedWeakDerivative volume Ω (endUnitAxis i) (F i∘J) (S i))→
    (∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (J y)) (G∘J) φ x)=0)→
    ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Ω,
      actualNewtonMatrixContraction (actualGraphQuasilinearPrincipal F J) (fun y i j=>W i j y) x=
      actualGraphQuasilinearSource F G J V x := by
  intro J V S fC gC sI gI chain weak
  have P := actualGraph_original_weak_flux_same_divergence_density Ω (fun i=>F i∘J) S (G∘J)
    fC gC sI gI chain weak
  exact P.mono (fun x e=>actualGraph_actual_quasilinear_source_contracts F G J V W x e)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_actual_quasilinear_source_contracts
#print axioms EMClassification.Tod4.actualGraph_actual_quasilinear_weak_nonderiv_density
