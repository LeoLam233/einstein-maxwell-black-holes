import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_CUTOFF_R2

/-! The energy cut's derivatives are truly supported in the
transition annulus, and vanish on the whole well-inside germ. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

theorem actualNewton_energy_cut_germ_one
    (r : ℝ) (hr : 0<r) (x : SpaceModel) (hx : ‖x‖<r) :
    actualNewtonEnergyScaledCut r=ᶠ[𝓝 x] (fun _=>1) := by
  have hB : ball (0:SpaceModel) r ∈ 𝓝 x := isOpen_ball.mem_nhds (by
    simpa only [mem_ball,dist_zero_right] using hx)
  filter_upwards [hB] with y hy
  apply actualNewton_energy_fixed_cut.2.2.2.2
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
  have E : ‖y‖<r := by simpa only [mem_ball,dist_zero_right] using hy
  rw [mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ hr).2 (by simpa only [one_mul] using E.le)

theorem actualNewton_energy_cut_germ_zero
    (r : ℝ) (hr : 0<r) (x : SpaceModel) (hx : 2*r<‖x‖) :
    actualNewtonEnergyScaledCut r=ᶠ[𝓝 x] (fun _=>0) := by
  have S : IsOpen ((closedBall (0:SpaceModel) (2*r))ᶜ) := isClosed_closedBall.isOpen_compl
  have hB : (closedBall (0:SpaceModel) (2*r))ᶜ ∈ 𝓝 x := S.mem_nhds (by
    simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hx)
  filter_upwards [hB] with y hy
  change actualNewtonEnergyCut (r⁻¹ • y)=0
  apply image_eq_zero_of_notMem_tsupport
  intro hy'
  have B : ‖r⁻¹ • y‖≤2 := by
    simpa only [mem_closedBall,dist_zero_right] using actualNewton_energy_fixed_cut.2.2.1 hy'
  apply hy
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,mul_comm,←div_eq_mul_inv] at B
  exact (mem_closedBall.2 (by simpa only [dist_zero_right] using (div_le_iff₀ hr).1 B))

theorem actualNewton_energy_cut_local_const_derivatives
    (r : ℝ) (hr : 0<r) (x : SpaceModel)
    (hx : ‖x‖<r ∨ 2*r<‖x‖) (i j : Ix3) :
    graphDir (endUnitAxis i) (actualNewtonEnergyScaledCut r) x=0 ∧
      graphCoreHessian (actualNewtonEnergyScaledCut r) x i j=0 := by
  let Φ := actualNewtonEnergyScaledCut r
  have p (y : SpaceModel) (hy : ‖y‖<r ∨ 2*r<‖y‖) (k : Ix3) :
      graphDir (endUnitAxis k) Φ y=0 := by
    unfold graphDir
    rcases hy with h|h
    · rw [(actualNewton_energy_cut_germ_one r hr y h).fderiv_eq]
      simp
    · rw [(actualNewton_energy_cut_germ_zero r hr y h).fderiv_eq]
      simp
  refine ⟨p x hx i,?_⟩
  have hY : ∀ᶠ y in 𝓝 x,‖y‖<r ∨ 2*r<‖y‖ := by
    rcases hx with h|h
    · exact ((isOpen_lt continuous_norm continuous_const).eventually_mem h).mono (fun _ hh=>Or.inl hh)
    · exact ((isOpen_lt continuous_const continuous_norm).eventually_mem h).mono (fun _ hh=>Or.inr hh)
  have S : graphDir (endUnitAxis j) Φ=ᶠ[𝓝 x] fun _=>0 := hY.mono (fun y hy=>p y hy j)
  change fderiv ℝ (graphDir (endUnitAxis j) Φ) x (endUnitAxis i)=0
  rw [S.fderiv_eq]
  simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_energy_cut_germ_one
#print axioms EMClassification.Tod4.actualNewton_energy_cut_germ_zero
#print axioms EMClassification.Tod4.actualNewton_energy_cut_local_const_derivatives