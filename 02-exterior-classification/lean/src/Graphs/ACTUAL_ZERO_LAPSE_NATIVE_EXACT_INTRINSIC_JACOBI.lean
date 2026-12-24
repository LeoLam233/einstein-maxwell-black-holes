import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_NORMAL_INVERSE_FIRST_JET
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_JACOBI_DIRECT_R5

/-! The signed ordinary-coordinate sum in the normal-frame
Killing identity is exactly the scalar Laplace--Beltrami value
for this same induced h and the physical function −g(n,T). -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_true_restricted_Killing_pair_trace_reads_same_intrinsic_laplacian
    (G : Cov2) (j n T : SpaceModel→SpaceTimeModel)
    (h : SpatialCov2) (O : Set SpaceModel) (o : IsOpen O) (x : SpaceModel) (X : x∈O)
    (h₀ : h x=1) (hc : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) O)
    (hd : ∀ y∈O,(h y).det≠0)
    (hz : ∀ i j a,fderiv ℝ (fun y=>h y i j) x a=0)
    (w : ℝ)
    (D : ∀ i : Ix3,DifferentiableAt ℝ
      (fun y=>fderiv ℝ (graphWrittenPair G j n T) y (endUnitAxis i)) x)
    (P : -(∑ i : Ix3,fderiv ℝ
      (fun y=>fderiv ℝ (graphWrittenPair G j n T) y (endUnitAxis i)) x (endUnitAxis i))=
        (-chartB G (j x) (n x) (T x))*w) :
    actualHorizontalIntrinsicLaplacian h (fun y=>-graphWrittenPair G j n T y) x=
      (-chartB G (j x) (n x) (T x))*w := by
  obtain ⟨N,DH,H0,Γ⟩ := actualGraph_normal_chart_produces_true_inverse_and_connection_traces h O o x X h₀ hc hd hz
  let f := graphWrittenPair G j n T
  have E (i : Ix3) : (fun y=>fderiv ℝ (fun z=>-f z) y (endUnitAxis i))=
      (fun y=>-fderiv ℝ f y (endUnitAxis i)) := by
    funext y
    rw [fderiv_fun_neg,_root_.neg_apply]
  have D' (i : Ix3) : DifferentiableAt ℝ
      (fun y=>fderiv ℝ (fun z=>-f z) y (endUnitAxis i)) x := E i ▸ (D i).neg
  change actualHorizontalIntrinsicLaplacian h (fun y=>-f y) x=_
  rw [actualGraph_normal_chart_laplacian_is_same_physical_diagonal_hessian h (fun y=>-f y) x
    N DH (fun i j=>H0 i j _) D' (fun i j=>Γ i j i)]
  simp_rw [E,fderiv_fun_neg,_root_.neg_apply,Finset.sum_neg_distrib]
  exact P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_restricted_Killing_pair_trace_reads_same_intrinsic_laplacian
