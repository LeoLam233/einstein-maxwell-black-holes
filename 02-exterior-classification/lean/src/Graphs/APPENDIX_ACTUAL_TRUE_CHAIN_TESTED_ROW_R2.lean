import TOD4_GRAPH_APPENDIX_ACTUAL_SCALAR_TRAJECTORY_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_ONE_WEAK_CHAIN_LIMIT_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_TESTED_CHAIN_LIMIT_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! True original nonlinear row: if the canonical approximating
jet supplies its own same 1-jet and second weak jet limits, each
X/U/P term passes to the exact differentiated flux density. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphNonlinearRowDerivative
    (F : ActualGraphFullJet→ℝ) (J : SpaceModel→ActualGraphFullJet)
    (V : Ix3→SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ)
    (i : Ix3) (x : SpaceModel) : ℝ :=
  let D := fderiv ℝ F (J x)
  D (endUnitAxis i,0,0)+V i x*D (0,1,0)+
    ∑ j : Ix3,D (0,0,endUnitAxis j)*W i j x

theorem actualGraph_same_nonlinear_scalar_row_tested_chain
    (Ω : Opens SpaceModel) (F : ActualGraphFullJet→ℝ)
    (U : ℕ→SpaceModel→ℝ) (J : SpaceModel→ActualGraphFullJet)
    (V : Ix3→SpaceModel→ℝ) (W : Ix3→Ix3→SpaceModel→ℝ)
    (i : Ix3)
    (su : ∀ n,ContDiff ℝ ∞ (U n))
    (sf : ∀ n,ContDiffOn ℝ 1 (F ∘ actualGraphFullJetDisplay (U n)) Ω)
    (dF : ∀ n x,x∈Ω→DifferentiableAt ℝ F (actualGraphFullJetDisplay (U n) x))
    (fL : ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n=>F ∘ actualGraphFullJetDisplay (U n)) (F ∘ J))
    (xL : ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n x=>fderiv ℝ F (actualGraphFullJetDisplay (U n) x) (endUnitAxis i,0,0))
      (fun x=>fderiv ℝ F (J x) (endUnitAxis i,0,0)))
    (vL : ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n x=>(fderiv ℝ (U n) x (endUnitAxis i))*(fderiv ℝ F (actualGraphFullJetDisplay (U n) x) (0,1,0)))
      (fun x=>V i x*fderiv ℝ F (J x) (0,1,0)))
    (wL : ∀ j,ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω)
      (fun n x=>fderiv ℝ F (actualGraphFullJetDisplay (U n) x) (0,0,endUnitAxis j)*
        graphCoreHessian (U n) x i j)
      (fun x=>fderiv ℝ F (J x) (0,0,endUnitAxis j)*W i j x)) :
    TestedWeakDerivative volume Ω (endUnitAxis i) (F ∘ J) (actualGraphNonlinearRowDerivative F J V W i) ∧
    MemLp (actualGraphNonlinearRowDerivative F J V W i) 2 ((volume : Measure SpaceModel).restrict Ω) := by
  let Jn := fun n=>actualGraphFullJetDisplay (U n)
  let Fn := fun n=>F ∘ Jn n
  let Vn := fun n j x=>fderiv ℝ (U n) x (endUnitAxis j)
  let Wn := fun n i j x=>graphCoreHessian (U n) x i j
  let N := fun n=>actualGraphNonlinearRowDerivative F (Jn n) (Vn n) (Wn n) i
  let D := actualGraphNonlinearRowDerivative F J V W i
  have G : ActualGraphScalarL2Trajectory ((volume : Measure SpaceModel).restrict Ω) N D := by
    have T := (xL.add vL).add (((wL 0).add (wL 1)).add (wL 2))
    let X := fun n x=>fderiv ℝ F (Jn n x) (endUnitAxis i,0,0)
    let B := fun n x=>Vn n i x*fderiv ℝ F (Jn n x) (0,1,0)
    let P := fun j n x=>fderiv ℝ F (Jn n x) (0,0,endUnitAxis j)*Wn n i j x
    let X' := fun x=>fderiv ℝ F (J x) (endUnitAxis i,0,0)
    let B' := fun x=>V i x*fderiv ℝ F (J x) (0,1,0)
    let P' := fun j x=>fderiv ℝ F (J x) (0,0,endUnitAxis j)*W i j x
    have A : N=(fun n x=>(X n x+B n x)+((P 0 n x+P 1 n x)+P 2 n x)) := by
      funext n x
      simp only [N,actualGraphNonlinearRowDerivative,Fin.sum_univ_three,X,B,P]
    have E : D=(fun x=>(X' x+B' x)+((P' 0 x+P' 1 x)+P' 2 x)) := by
      funext x
      simp only [D,actualGraphNonlinearRowDerivative,Fin.sum_univ_three,X',B',P']
    rw [A,E]
    exact T
  have e (n : ℕ) (x : SpaceModel) (hx : x∈Ω) :
      chartDirectional (endUnitAxis i) (Fn n) x=N n x := by
    have c := actualGraph_same_smooth_jet_chain F (U n) x i (dF n x hx)
      ((su n).differentiable (by simp) x)
      (((su n).fderiv_right (m:=1) (by simp)).differentiable (by simp) x)
    exact c
  have trueWeak (n : ℕ) : TestedWeakDerivative volume Ω (endUnitAxis i) (Fn n) (N n) := by
    intro φ hφ
    have H := actualGraph_integrate_smooth_flux_on_test Ω (endUnitAxis i) (Fn n) φ hφ (sf n)
    have q : (∫ x,φ x*N n x)=(∫ x,φ x*chartDirectional (endUnitAxis i) (Fn n) x) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change φ x*N n x=φ x*chartDirectional (endUnitAxis i) (Fn n) x
      by_cases hx : x∈Ω
      · rw [e n x hx]
      · rw [image_eq_zero_of_notMem_tsupport (fun hn=>hx (hφ.2.2 hn)),zero_mul,zero_mul]
    rw [q]
    linarith only [H]
  exact ⟨actualGraph_same_single_direction_weak_limit Ω (endUnitAxis i) Fn N (F∘J) D
    fL.sequence G.sequence fL.limit G.limit fL.strong G.strong trueWeak,G.limit⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_nonlinear_scalar_row_tested_chain
