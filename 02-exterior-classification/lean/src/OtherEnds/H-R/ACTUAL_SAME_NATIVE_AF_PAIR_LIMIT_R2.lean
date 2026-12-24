import TOD6_OTHER_END_ACTUAL_CORNER_NORMALS_JOINT_LIMIT_NONZERO_GAP
import DOC_ACTUAL_AF_ZEROTH_RADIUS_R2
open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

/-- The true varying native AF metric is read in the same Cartesian
coefficients when both actual rotating cut vectors converge. This
pays the passage of all normalized inner products to their one
common flat limiting frame. -/
theorem other_end_actual_same_native_AF_pair_converges_from_component_limits
    {r α : ℝ} {h K : SpatialCov2} (af : AFFalloff r α h K)
    (x V W : ℕ → SpaceModel) (v w : SpaceModel)
    (hR : Tendsto (fun n => ‖x n‖) atTop atTop)
    (hV : Tendsto V atTop (𝓝 v)) (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ∑ i : Ix3, ∑ j : Ix3, h (x n) i j * V n i * W n j)
      atTop (𝓝 (∑ i : Ix3, v i * w i)) := by
  let δ : Ix3 → Ix3 → ℝ := fun i j => if i=j then 1 else 0
  have ht (i j : Ix3) : Tendsto (fun n => h (x n) i j) atTop (𝓝 (δ i j)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R,_,hC⟩ := af.common_zeroth_radius (δ:=ε/2) (half_pos hε)
    filter_upwards [hR.eventually (eventually_gt_atTop R)] with n hn
    rw [Real.dist_eq]
    exact ((hC (x n) hn i j).1).trans_lt (half_lt_self hε)
  have hVi (i : Ix3) : Tendsto (fun n => V n i) atTop (𝓝 (v i)) :=
    ((EuclideanSpace.proj i).continuous.tendsto v).comp hV
  have hWi (i : Ix3) : Tendsto (fun n => W n i) atTop (𝓝 (w i)) :=
    ((EuclideanSpace.proj i).continuous.tendsto w).comp hW
  have hh : Tendsto (fun n => ∑ i : Ix3, ∑ j : Ix3, h (x n) i j * V n i * W n j)
      atTop (𝓝 (∑ i : Ix3, ∑ j : Ix3, δ i j * v i * w j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((ht i j).mul (hVi i)).mul (hWi j)
  have hEq : (∑ i : Ix3, ∑ j : Ix3, δ i j * v i * w j) = ∑ i : Ix3, v i * w i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [δ]
    · intro j _ hne
      simp [δ,Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  rwa [hEq] at hh

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_native_AF_pair_converges_from_component_limits

