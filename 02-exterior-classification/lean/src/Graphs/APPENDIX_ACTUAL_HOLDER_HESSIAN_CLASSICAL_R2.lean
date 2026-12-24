import TOD4_SCHAUDER_ACTUAL_NEWTON_HOLDER_OPERATOR
import TOD4_GRAPH_APPENDIX_ACTUAL_UNIFORM_DERIVATIVE_LIMIT_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_MOLLIFIER_UNIFORM_HOLDER_R2
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! Recover the same compact graph as C² once its weak Hessian
has the original Hölder representatives. No alteration of the
graph or prediction of pointwise differentiability is needed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators Convolution
noncomputable section

set_option maxHeartbeats 1600000 in
theorem actualGraph_same_weak_Holder_hessian_classical
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ) (w : Ix3→Ix3→SpaceModel→ℝ)
    (ui : Integrable u volume) (vi : ∀ j,Integrable (v j) volume)
    (wi : ∀ i j,Integrable (w i j) volume)
    (uv : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) u (v j))
    (vw : ∀ i j,TestedWeakDerivative volume ⊤ (endUnitAxis i) (v j) (w i j))
    (α C : ℝ) (hα : 0<α) (hC : 0≤C)
    (uH : ∀ x y,|u x-u y|≤C*‖x-y‖^α)
    (vH : ∀ j x y,|v j x-v j y|≤C*‖x-y‖^α)
    (wH : ∀ i j x y,|w i j x-w i j y|≤C*‖x-y‖^α) :
    ContDiff ℝ 2 u ∧ (∀ j,graphDir (endUnitAxis j) u=v j) ∧
      ∀ x i j,graphCoreHessian u x i j=w i j x := by
  let φ := actualGraphShrinkingKernel
  let m := fun (f : SpaceModel→ℝ) n=>realMollification volume ((φ n).normed volume) f
  have c (n : ℕ) : ContDiff ℝ ∞ ((φ n).normed (volume : Measure SpaceModel)) := (φ n).contDiff_normed
  have k (n : ℕ) : HasCompactSupport ((φ n).normed (volume : Measure SpaceModel)) := (φ n).hasCompactSupport_normed
  have sm (f : SpaceModel→ℝ) (i : Integrable f volume) (n : ℕ) : ContDiff ℝ ∞ (m f n) :=
    (k n).contDiff_convolution_right (lsmul ℝ ℝ) i.locallyIntegrable (c n)
  have de (f : SpaceModel→ℝ) (g : Ix3→SpaceModel→ℝ) (i : Integrable f volume)
      (h : ∀ j,TestedWeakDerivative volume ⊤ (endUnitAxis j) f (g j))
      (gH : ∀ j x y,|g j x-g j y|≤C*‖x-y‖^α)
      (gi : ∀ j,Integrable (g j) volume)
      (fH : ∀ x y,|f x-f y|≤C*‖x-y‖^α) :
      ∀ x,HasFDerivAt f (actualGraphDerivativeAssemble (fun x j=>g j x) x) x := by
    have a := actualGraph_shrinking_kernel_uniform_Holder f i α C hα hC fH
    have b (j : Ix3) := actualGraph_shrinking_kernel_uniform_Holder (g j) (gi j) α C hα hC (gH j)
    exact actualGraph_fréchet_uniform_same_three_slopes (m f) f (fun n x j=>m (g j) n x)
      (fun x j=>g j x) a b (fun n=>(sm f i n).differentiable (by simp))
      (fun n x j=>tested_derivative_mollifies (endUnitAxis j) i (c n) (k n) (h j) x)
  have fD := de u v ui uv vH vi uH
  have vD (j : Ix3) := de (v j) (fun i=>w i j) (vi j) (fun i=>vw i j)
    (fun i=>wH i j) (fun i=>wi i j) (vH j)
  have col (i : Ix3) (q : SpaceModel→Ix3→ℝ) (x : SpaceModel) :
      actualGraphDerivativeAssemble q x (endUnitAxis i)=q x i := by
    rw [actualGraphDerivativeAssemble_reads]
    rw [Finset.sum_eq_single i]
    · have V : endUnitAxis i i=1 := by simp [endUnitAxis]
      rw [V,one_mul]
    · intro j _ h
      have V : endUnitAxis i j=0 := by simp [endUnitAxis,Ne.symm h]
      rw [V,zero_mul]
    · simp
  have fg (j : Ix3) : graphDir (endUnitAxis j) u=v j := by
    funext x
    change fderiv ℝ u x (endUnitAxis j)=_
    rw [(fD x).fderiv,col]
  have hg (x : SpaceModel) (i j : Ix3) : graphCoreHessian u x i j=w i j x := by
    unfold graphCoreHessian
    rw [fg j]
    change fderiv ℝ (v j) x (endUnitAxis i)=_
    rw [(vD j x).fderiv,col]
  have cv (i j : Ix3) : Continuous (w i j) :=
    actualNewton_scalarHolder_continuous (w i j) α C hα (wH i j)
  have av (j : Ix3) : Continuous (fun x=>actualGraphDerivativeAssemble (fun x i=>w i j x) x) := by
    unfold actualGraphDerivativeAssemble
    exact continuous_finsetSum _ (fun i _=>(cv i j).smul continuous_const)
  have v1 (j : Ix3) : ContDiff ℝ 1 (v j) := by
    rw [show (1:WithTop ENat)=(0:WithTop ENat)+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x=>(vD j x).differentiableAt,by simp,?_⟩
    rw [funext (fun x=>(vD j x).fderiv)]
    exact contDiff_zero.mpr (av j)
  refine ⟨?_,fg,hg⟩
  rw [show (2:WithTop ENat)=(1:WithTop ENat)+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨fun x=>(fD x).differentiableAt,by simp,?_⟩
  rw [funext (fun x=>(fD x).fderiv)]
  unfold actualGraphDerivativeAssemble
  exact ContDiff.sum (fun j _=>(v1 j).smul contDiff_const)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_weak_Holder_hessian_classical
