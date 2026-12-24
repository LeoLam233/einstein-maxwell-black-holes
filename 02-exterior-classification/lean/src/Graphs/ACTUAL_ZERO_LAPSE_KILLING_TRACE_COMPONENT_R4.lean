import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_DIAG_HESSIAN_R2
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_RICCI_MIXED_TRACE_R3
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_KILLING_CURVATURE_LINEAR_THIRD_R2
import TOD4_GRAPH_JACOBI_CURVATURE_TRACE_R5

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_Killing_ambient_trace_in_arbitrary_spacelike_normal_frame
    (G : Cov2) (T : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y)
    (S : ContDiffAt ℝ (1+1) T x) (K : normKillingNear G T x)
    (e : Ix4→SpaceTimeModel) (orth : ∀ i j,chartB G x (e i) (e j)=normDFrame i j)
    (l : ℝ) (b : Ix3→ℝ)
    (V : T x=l • e 0+∑ j : Ix3,b j • e j.succ) :
    -(∑ i : Ix3,chartB G x (e 0) (normChartNablaTwo G T x (e i.succ) (e i.succ)))=
      l*normActualHamiltonianRicci G x e 0 0+
        ∑ j : Ix3,b j*normActualHamiltonianRicci G x e 0 j.succ := by
  let Q (i : Ix3) (Y : SpaceTimeModel) := normLowerCurvature G x (e i.succ) (e 0) Y (e i.succ)
  have H (i : Ix3) : chartB G x (e 0) (normChartNablaTwo G T x (e i.succ) (e i.succ))= -Q i (T x) :=
    actualGraph_Killing_diagonal_ambient_hessian G T x _ _ M S K
  have E : -(∑ i : Ix3,chartB G x (e 0) (normChartNablaTwo G T x (e i.succ) (e i.succ)))=
      ∑ i : Ix3,Q i (T x) := by simp_rw [H,Finset.sum_neg_distrib,neg_neg]
  rw [E]
  have N : (∑ i : Ix3,Q i (e 0))=normActualHamiltonianRicci G x e 0 0 := by
    rw [norm_actual_hamiltonian_ricci_diagonal M near e orth 0,
      norm_actual_hamiltonian_curvature_0000,neg_zero,zero_add]
    rfl
  have L (i : Ix3) : Q i (T x)=l*Q i (e 0)+∑ j : Ix3,b j*Q i (e j.succ) :=
    actualGraph_lower_curvature_third_decompose G x (e i.succ) (e 0) (e i.succ)
      (T x) (e 0) (fun j=>e j.succ) l b V
  calc
    _ = l*(∑ i : Ix3,Q i (e 0))+
          ∑ i : Ix3,∑ j : Ix3,b j*Q i (e j.succ) := by
        simp_rw [L,Finset.sum_add_distrib,Finset.mul_sum]
    _ = l*(∑ i : Ix3,Q i (e 0))+
          ∑ j : Ix3,b j*(∑ i : Ix3,Q i (e j.succ)) := by
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _=>by rw [Finset.mul_sum])
    _ = _ := by
        rw [N]
        congr 1
        exact Finset.sum_congr rfl (fun j _=>congrArg (fun u : ℝ=>b j*u)
          (actualGraph_Killing_frame_curvature_trace_symmetric_slots M near e orth j))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Killing_ambient_trace_in_arbitrary_spacelike_normal_frame
