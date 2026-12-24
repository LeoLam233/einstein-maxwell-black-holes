import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CLASSICAL_DRIFT_EXACT_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_JOINT_UNIFORM_JET_LIMIT_R2

/-! Taking the real joint C² limit in one written chart
preserves the original linear equation with its true drift
and exact f, including the low order piece that was not
frozen in the local Schauder operator. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open scoped Topology BigOperators
noncomputable section

theorem actualFilling_same_linear_hessian_equation_survives_jet_limit
    (O : Opens SpaceModel) (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : Ix3→SpaceModel→ℝ)
    (u f : ℕ→SpaceModel→ℝ) (U F : SpaceModel→ℝ)
    (j : ∀ x∈O,∀ i,Tendsto (fun n=>graphDir (endUnitAxis i) (u n) x) atTop
      (𝓝 (graphDir (endUnitAxis i) U x)))
    (h : ∀ x∈O,∀ i k,Tendsto (fun n=>graphCoreHessian (u n) x i k) atTop
      (𝓝 (graphCoreHessian U x i k)))
    (fL : ∀ x∈O,Tendsto (fun n=>f n x) atTop (𝓝 (F x)))
    (eq : ∀ n x,x∈O→actualNewtonMatrixContraction A (graphCoreHessian (u n)) x=
      actualGraphDriftCorrectedLoad (f n) b (u n) x) :
    ∀ x∈O,actualNewtonMatrixContraction A (graphCoreHessian U) x=
      actualGraphDriftCorrectedLoad F b U x := by
  intro x xO
  have LH (i : Ix3) : Tendsto
      (fun n=>∑ k : Ix3,A x i k*graphCoreHessian (u n) x i k) atTop
      (𝓝 (∑ k : Ix3,A x i k*graphCoreHessian U x i k)) :=
    tendsto_finsetSum _ (fun k _=>(h x xO i k).const_mul (A x i k))
  have L : Tendsto (fun n=>actualNewtonMatrixContraction A (graphCoreHessian (u n)) x) atTop
      (𝓝 (actualNewtonMatrixContraction A (graphCoreHessian U) x)) :=
    tendsto_finsetSum _ (fun i _=>LH i)
  have Q : Tendsto (fun n=>∑ i : Ix3,b i x*graphDir (endUnitAxis i) (u n) x) atTop
      (𝓝 (∑ i : Ix3,b i x*graphDir (endUnitAxis i) U x)) :=
    tendsto_finsetSum _ (fun i _=>(j x xO i).const_mul (b i x))
  have R : Tendsto (fun n=>actualGraphDriftCorrectedLoad (f n) b (u n) x) atTop
      (𝓝 (actualGraphDriftCorrectedLoad F b U x)) := (fL x xO).sub Q
  have E : (fun n=>actualNewtonMatrixContraction A (graphCoreHessian (u n)) x)=
      (fun n=>actualGraphDriftCorrectedLoad (f n) b (u n) x) := funext (fun n=>eq n x xO)
  rw [E] at L
  exact tendsto_nhds_unique L R

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_linear_hessian_equation_survives_jet_limit