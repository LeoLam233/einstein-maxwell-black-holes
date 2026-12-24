import TOD4_SCHAUDER_ACTUAL_ORIGINAL_GERM_RETURN
import TOD4_SCHAUDER_ACTUAL_SCALED_AFFINE_HESSIAN
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2
import TOD4_SCHAUDER_ACTUAL_CLASSICAL_HESSIAN_AFFINE_R5

/-! The second-order affine chart return for the same real
classical representative. Both coordinate Hessian indices
are transformed by the exact inverse linear chart map. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_classical_local_same_ordinary_second_derivative
    (u : SpaceModel→ℝ) (x : SpaceModel) (uC : ContDiffAt ℝ 2 u x) (v w : SpaceModel) :
    graphDir v (graphDir w u) x=(fderiv ℝ (fderiv ℝ u) x v) w := by
  have U : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((uC.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  have H := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x U.hasFDerivAt
  exact congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D v) H.fderiv

theorem actualGraph_classical_local_composed_affine_Hessian
    (u : SpaceModel→ℝ) (O : Opens SpaceModel) (uC : ContDiffOn ℝ 2 u O)
    (z : SpaceModel) (L : SpaceModel→L[ℝ]SpaceModel) (x : SpaceModel) (i j : Ix3)
    (hx : z+L x∈O) :
    let a := fun y=>z+L y
    let M : Matrix Ix3 Ix3 ℝ := fun k i=>L (endUnitAxis i) k
    graphCoreHessian (u∘a) x i j=(M.transpose*(show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a x))*M) i j := by
  intro a M
  let e := endUnitAxis
  have A (y : SpaceModel) : HasFDerivAt a L y := L.hasFDerivAt.const_add z
  have ac : Continuous a := continuous_const.add L.continuous
  have n : ∀ᶠ y in 𝓝 x,a y∈O :=
    ac.continuousAt.eventually (O.isOpen.mem_nhds (show a x∈O from hx))
  have D (v : SpaceModel) : graphDir v (u∘a)=ᶠ[𝓝 x]graphDir (L v) u∘a := by
    filter_upwards [n] with y hy
    have hyD := (uC.contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    have h := (hyD.hasFDerivAt.comp y (A y)).fderiv
    change fderiv ℝ (u∘a) y v=fderiv ℝ u (a y) (L v)
    rw [h,ContinuousLinearMap.comp_apply]
  have uA := uC.contDiffAt (O.isOpen.mem_nhds (show a x∈O from hx))
  have B (v : SpaceModel) : DifferentiableAt ℝ (graphDir v u) (a x) :=
    (((uA.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have E : graphDir (e i) (graphDir (e j) (u∘a)) x=
      graphDir (L (e i)) (graphDir (L (e j)) u) (a x) := by
    have H := ((B (L (e j))).hasFDerivAt.comp x (A x)).fderiv
    change fderiv ℝ (graphDir (e j) (u∘a)) x (e i)=fderiv ℝ (graphDir (L (e j)) u) (a x) (L (e i))
    rw [(D (e j)).fderiv_eq,H,ContinuousLinearMap.comp_apply]
  change graphDir (e i) (graphDir (e j) (u∘a)) x=_
  rw [E,actualGraph_classical_local_same_ordinary_second_derivative u (a x) uA]
  let H := fderiv ℝ (fderiv ℝ u) (a x)
  have p (j : Ix3) : L (e j)=∑ k : Ix3,M k j • e k := (sum_smul_endUnitAxis (L (e j))).symm
  let B : Matrix Ix3 Ix3 ℝ := fun k l=>graphCoreHessian u (a x) k l
  have hslot (k l : Ix3) : B k l=H (e k) (e l) :=
    actualGraph_classical_local_same_ordinary_second_derivative u (a x) uA (e k) (e l)
  have h₁ : H (L (e i))=∑ k : Ix3,M k i • H (e k) := by
    conv_lhs => rw [p i,map_sum]
    exact Finset.sum_congr rfl (fun k _=>H.map_smul (M k i) (e k))
  have h₂ (k : Ix3) : H (e k) (L (e j))=∑ l : Ix3,M l j*H (e k) (e l) := by
    conv_lhs => rw [p j,map_sum]
    exact Finset.sum_congr rfl (fun l _=>(H (e k)).map_smul (M l j) (e l))
  have h₃ : H (L (e i)) (L (e j))=∑ k : Ix3,M k i*H (e k) (L (e j)) := by
    let P := ContinuousLinearMap.apply ℝ ℝ (L (e j))
    rw [h₁]
    change P (∑ k : Ix3,M k i • H (e k))=_
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _=>P.map_smul (M k i) (H (e k)))
  change H (L (e i)) (L (e j))=(M.transpose*B*M) i j
  rw [h₃]
  calc
    (∑ k : Ix3,M k i*H (e k) (L (e j))) =
        ∑ k : Ix3,∑ l : Ix3,M k i*(M l j*H (e k) (e l)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [h₂,Finset.mul_sum]
    _ = ∑ l : Ix3,∑ k : Ix3,M k i*(M l j*H (e k) (e l)) := Finset.sum_comm
    _ = _ := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.transpose_apply,hslot]
      ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_classical_local_same_ordinary_second_derivative
#print axioms EMClassification.Tod4.actualGraph_classical_local_composed_affine_Hessian
