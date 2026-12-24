import TOD4_S1_ACTUAL_TEMPORAL_WIDENED_OBSERVER_CONES_R4
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 450000 in
/-- The actual auxiliary metric has uniform comparison constants on a
fixed compact physical chart, using the real unit sphere of the chart.
These constants are chosen before any normalized curve. -/
theorem actualS1_auxiliary_positive_chart_compact_two_sided_speed
    (A : SpaceTimeModel→ChartBilinear)
    (K : Set SpaceTimeModel) (Kc : IsCompact K)
    (AC : ContinuousOn A K)
    (pos : ∀ x∈K,∀ u : SpaceTimeModel,u≠0→0<A x u u) :
    ∃ c>0,∃ C>0,∀ x∈K,∀ u : SpaceTimeModel,c*‖u‖^2≤A x u u ∧ A x u u≤C*‖u‖^2 := by
  let P := K×ˢ sphere (0:SpaceTimeModel) 1
  let f := fun z : SpaceTimeModel×SpaceTimeModel=>A z.1 z.2 z.2
  have Pc : IsCompact P := Kc.prod (isCompact_sphere _ _)
  have FC : ContinuousOn f P :=
    (((AC.comp continuous_fst.continuousOn (fun _ h=>h.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  have normOne (u : SpaceTimeModel) (U : u∈sphere (0:SpaceTimeModel) 1) : ‖u‖=1 := by
    simpa only [mem_sphere,dist_zero_right] using U
  have ext (u : SpaceTimeModel) (U : u≠0) :
      ‖u‖⁻¹ • u∈sphere (0:SpaceTimeModel) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr U)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr U)]
  by_cases hP : P.Nonempty
  · obtain ⟨z,Z,M⟩ := Pc.exists_isMinOn hP FC
    have zn : z.2≠0 := by
      intro e
      have U := normOne z.2 Z.2
      rw [e,norm_zero] at U
      exact zero_ne_one U
    have zP : 0<f z := pos z.1 Z.1 z.2 zn
    obtain ⟨C,bC⟩ := Pc.exists_bound_of_continuousOn FC
    refine ⟨f z,zP,|C|+1,by positivity,fun x X u=>?_⟩
    by_cases u0 : u=0
    · subst u
      simp
    · let v := ‖u‖⁻¹ • u
      have vP : (x,v)∈P := ⟨X,ext u u0⟩
      have r : u=‖u‖ • v := by
        dsimp only [v]
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr u0),one_smul]
      have H : A x u u=‖u‖^2*f (x,v) := by
        change A x u u=‖u‖^2*A x v v
        conv_lhs => rw [r]
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]
        ring
      have L : f z≤f (x,v) := M vP
      have U : f (x,v)≤|C|+1 := (le_abs_self _).trans
        ((bC _ vP).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
      rw [H]
      constructor
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left L (sq_nonneg ‖u‖)
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left U (sq_nonneg ‖u‖)
  · refine ⟨1,zero_lt_one,1,zero_lt_one,fun x X u=>?_⟩
    by_cases E : u=0
    · subst u
      simp
    · have hh : (x,‖u‖⁻¹ • u)∈P := ⟨X,ext u E⟩
      exact (hP ⟨(x,‖u‖⁻¹ • u),hh⟩).elim

/-- An actual unit auxiliary velocity in a truly widened Lorentz cone
produces exactly the Euclidean chart speed and shrinking defect used in
the compact-limit theorem. The original future sign is unchanged. -/
theorem actualS1_same_auxiliary_unit_velocity_pays_chart_widening_defect
    (B : ChartBilinear) (sym : ∀ u v,B u v=B v u)
    (V u : SpaceTimeModel) (T : B V V<0) (e C : ℝ)
    (e0 : 0≤e) (C0 : 0<C)
    (aux : horizon_auxiliary_observer_form B V u u=1)
    (bound : horizon_auxiliary_observer_form B V u u≤C*‖u‖^2)
    (widened : actualS1WidenedObserverConeForm B V e u u≤0)
    (future : actualS1WidenedObserverConeForm B V e u V≤0) :
    (Real.sqrt C)⁻¹≤‖u‖ ∧ B u u≤(e*C)*‖u‖^2 ∧ B u V≤0 := by
  have H : 1≤C*‖u‖^2 := aux ▸ bound
  have H' := Real.sqrt_le_sqrt H
  rw [Real.sqrt_one,Real.sqrt_mul C0.le,Real.sqrt_sq (norm_nonneg _)] at H'
  have s0 : 0<Real.sqrt C := Real.sqrt_pos.mpr C0
  have W : (Real.sqrt C)⁻¹≤‖u‖ := by
    rw [←one_div]
    exact (div_le_iff₀ s0).mpr (by simpa only [mul_comm] using H')
  rw [actualS1_widened_observer_quadratic_same_metric] at widened
  have B0 : B u u≤e*horizon_auxiliary_observer_form B V u u := sub_nonpos.mp widened
  have B1 := B0.trans (mul_le_mul_of_nonneg_left bound e0)
  rw [←mul_assoc] at B1
  rw [(actualS1_widened_observer_preserves_same_future_sign B sym V u T e e0).1] at future
  have positive : 0<1+e := by linarith only [e0]
  have F : B u V≤0 := by
    by_contra h
    exact (not_le_of_gt (mul_pos positive (lt_of_not_ge h))) future
  exact ⟨W,B1,F⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_positive_chart_compact_two_sided_speed
#print axioms EMClassification.Tod4.actualS1_same_auxiliary_unit_velocity_pays_chart_widening_defect
