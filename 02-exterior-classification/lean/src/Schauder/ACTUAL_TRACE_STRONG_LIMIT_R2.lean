import TOD4_SCHAUDER_ACTUAL_STRONG_L2_MASS_OPERATIONS_R2
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! The scalar trace convergence is produced from the actual
three diagonal Hessian slots, and thus requires no extra
approximation of a different Laplacian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_strongL2_add_same_measure
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : ℕ→X→ℝ) (u v : X→ℝ)
    (If : ∀ n,MemLp (f n) 2 μ) (Ig : ∀ n,MemLp (g n) 2 μ)
    (Iu : MemLp u 2 μ) (Iv : MemLp v 2 μ)
    (F : Tendsto (fun n=>∫ x,(f n x-u x)^2 ∂μ) atTop (𝓝 0))
    (G : Tendsto (fun n=>∫ x,(g n x-v x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((f n x+g n x)-(u x+v x))^2 ∂μ) atTop (𝓝 0) := by
  have H : Tendsto (fun n=>∫ x,(-g n x-(-v x))^2 ∂μ) atTop (𝓝 0) := by
    simp_rw [show ∀ a b : ℝ,-a-(-b)=-(a-b) by intros; ring,neg_sq]
    exact G
  simpa only [sub_neg_eq_add] using
    actualGraph_strongL2_sub_same_measure f (fun n x=>-g n x) u (fun x=>-v x)
      If (fun n=>(Ig n).neg) Iu Iv.neg F H

theorem actualGraph_strongL2_true_trace_limit
    (U : ℕ→SpaceModel→Ix3→Ix3→ℝ) (V : SpaceModel→Ix3→Ix3→ℝ)
    (aI : ∀ n i,MemLp (fun x=>U n x i i) 2 volume)
    (bI : ∀ i,MemLp (fun x=>V x i i) 2 volume)
    (h : ∀ i,Tendsto (fun n=>∫ x,(U n x i i-V x i i)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((∑ i : Ix3,U n x i i)-(∑ i : Ix3,V x i i))^2) atTop (𝓝 0) := by
  have M := actualGraph_strongL2_add_same_measure
    (fun n x=>U n x 0 0) (fun n x=>U n x 1 1) (fun x=>V x 0 0) (fun x=>V x 1 1)
    (fun n=>aI n 0) (fun n=>aI n 1) (bI 0) (bI 1) (h 0) (h 1)
  have N := actualGraph_strongL2_add_same_measure
    (fun n x=>U n x 0 0+U n x 1 1) (fun n x=>U n x 2 2)
    (fun x=>V x 0 0+V x 1 1) (fun x=>V x 2 2)
    (fun n=>(aI n 0).add (aI n 1)) (fun n=>aI n 2) ((bI 0).add (bI 1)) (bI 2) M (h 2)
  simpa only [Fin.sum_univ_three,add_assoc] using N

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_strongL2_add_same_measure
#print axioms EMClassification.Tod4.actualGraph_strongL2_true_trace_limit
