import TOD2_REALIZATION_ORIGINAL_PHYSICAL_EQUATION_CONTINUITY_R4

/-! The exact physical equation is closed under an ordinary
true chart limit in the original Lorentz sheet. No choice of
one direction of approach or a pole phantom is required. -/
namespace EMClassification.ConverseGlue
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem converse_actual_electrovac_extends_along_original_eventual_chart_points
    {Y:Type*} (l:Filter Y) [NeBot l]
    (g F:Cov2) (x:SpaceTimeModel) (G:∀i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x)
    (N:(g x).det<0) (V:∀i j:Ix4,ContDiffAt ℝ ∞ (fun y=>F y i j) x)
    (z:Y→SpaceTimeModel) (L:Tendsto z l (𝓝 x))
    (E₀:∀ᶠ k in l,EinsteinMaxwellAt g F (z k)) :
    EinsteinMaxwellAt g F x := by
  have U := isUnit_iff_ne_zero.mpr N.ne
  have P := converse_actual_Ricci_smooth g x G U
  have S := converse_actual_emStress_smooth g F x G U V
  have H := converse_actual_hodge_Faraday_smooth g F x G N V
  refine ⟨fun i j=>?_,fun i j k=>?_,fun i j k=>?_⟩
  · have A := (P i j).continuousAt.tendsto.comp L
    have B := (contDiffAt_const.mul (S i j) :
      ContDiffAt ℝ ∞ (fun y=>(2:ℝ)*emStress g F y i j) x).continuousAt.tendsto.comp L
    exact tendsto_nhds_unique A (B.congr' (E₀.mono (fun n h=>(h.1 i j).symm)))
  · have A := (converse_actual_exterior_derivative_smooth F x V i j k).continuousAt.tendsto.comp L
    exact tendsto_nhds_unique A (tendsto_const_nhds.congr' (E₀.mono (fun n h=>(h.2.1 i j k).symm)))
  · have A := (converse_actual_exterior_derivative_smooth (hodgeTwo g F) x H i j k).continuousAt.tendsto.comp L
    exact tendsto_nhds_unique A (tendsto_const_nhds.congr' (E₀.mono (fun n h=>(h.2.2 i j k).symm)))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.converse_actual_electrovac_extends_along_original_eventual_chart_points
