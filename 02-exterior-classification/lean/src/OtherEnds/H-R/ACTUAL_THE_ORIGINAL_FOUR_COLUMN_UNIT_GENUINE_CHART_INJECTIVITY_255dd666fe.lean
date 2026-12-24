import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_BRANCH_ALL_LIFT_DATA_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_original_signed_unit_column_margin_is_the_same_lower_operator_price_on_every_tangent_displacement
    {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J:X→L[ℝ]Y) (d:ℝ) (hd:0<d) (h:∀ v:X,‖v‖=1 → d≤‖J v‖):
    (∀ u:X,d*‖u‖≤‖J u‖) ∧ Injective J:=by
  have hAll(u:X):d*‖u‖≤‖J u‖:=by
    by_cases hu:u=0
    · subst u
      simp only [norm_zero,mul_zero,map_zero,le_refl]
    · have hn:0<‖u‖:=norm_pos_iff.mpr hu
      have he:‖(‖u‖⁻¹:ℝ) • u‖=1:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      have hm:=h ((‖u‖⁻¹:ℝ) • u) he
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),←div_eq_inv_mul] at hm
      exact (le_div_iff₀ hn).mp hm
  refine ⟨hAll,?_⟩
  intro u v huv
  by_contra hne
  have hJ:J (u-v)=0:=by rw [map_sub,huv,sub_self]
  have hh:=hAll (u-v)
  rw [hJ,norm_zero] at hh
  exact (not_le_of_gt (mul_pos hd (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) hh
end
end EMClassification
#print axioms EMClassification.actual_original_signed_unit_column_margin_is_the_same_lower_operator_price_on_every_tangent_displacement
