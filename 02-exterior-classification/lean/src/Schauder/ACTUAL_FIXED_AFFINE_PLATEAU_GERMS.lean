import TOD4_SCHAUDER_ACTUAL_ORIGINAL_GERM_RETURN

/-! A fixed nonlinear-free affine pullback carries the one
cutoff plateau to a genuine open ball in the original chart. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_cutoff_all_inverse_points_in_one_plateau
    (z : SpaceModel) (E : SpaceModel≃L[ℝ]SpaceModel)
    (η : SpaceModel→ℝ) (η₀ : η=ᶠ[𝓝 (0:SpaceModel)] (fun _=>(1:ℝ))) :
    ∃ ρ>0,∀ x∈ball z ρ,η=ᶠ[𝓝 (E.symm (x-z))] (fun _=>(1:ℝ)) := by
  let q : SpaceModel→SpaceModel := fun x=>E.symm (x-z)
  have qc : Continuous q := E.symm.continuous.comp (continuous_id.sub continuous_const)
  have qz : q z=0 := by
    change E.symm (z-z)=0
    rw [sub_self,map_zero]
  obtain ⟨t,t₀,T⟩ := Metric.mem_nhds_iff.mp η₀
  have hz : z∈q ⁻¹' ball (0:SpaceModel) t := by
    change q z∈ball (0:SpaceModel) t
    rw [qz]
    exact mem_ball_self t₀
  have o : IsOpen (q ⁻¹' ball (0:SpaceModel) t) := isOpen_ball.preimage qc
  obtain ⟨ρ,ρ₀,S⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hz)
  refine ⟨ρ,ρ₀,fun x hx=>?_⟩
  have qx : q x∈ball (0:SpaceModel) t := S hx
  have r : ∀ᶠ y in 𝓝 (q x),y∈ball (0:SpaceModel) t := isOpen_ball.eventually_mem qx
  exact r.mono (fun y hy=>T hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_cutoff_all_inverse_points_in_one_plateau
