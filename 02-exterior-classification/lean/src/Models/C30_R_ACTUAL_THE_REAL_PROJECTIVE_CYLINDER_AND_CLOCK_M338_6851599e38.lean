import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_HORIZONTAL_SHIFT_COVECTOR_AND_SPATIAL_METRIC_ON_A_PHYSICAL_FINITE_FACE_HAVE_AN_EXACT_CLOCK_FREE_TWO_TANGENT_HF4EBA116D9_M100
import integration_tod3.RecoveryActualRoundPreInverse

/-! Resolve the original one-form using the *actual* transformed mixed row, including at a stationary ergosurface. For the original rank and its own clock, W(v)=(1-δ)dt(v)-δ g₀(T,v-dt(v)T). Consequently the normalized derivative in the true cylinder gives both the exact Kerr primitive and the untransformed Kerr metric, rather than assuming either as a last comparison with the model. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford SpinEnd PairedGeometry RestHarmonic StationaryRotation StationaryTransform Inverse
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10900000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_true_adapted_primitive_of_any_original_spacetime_rank_is_computed_by_its_transformed_metric_on_the_one_horizontal_part_of_each_genuine_velocity
    (G:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (δ:ℝ) (dz:δ≠0) (qz:1+G T T≠0)
    (own:dt T=1) (sym:∀u v:E,G u v=G v u) (v:E):
    let W:=knActualOriginalSectionPrimitiveCLM G T dt δ
    let B:=knActualOriginalSectionTransformedMetricCLM G T dt δ
    W v=(1-δ)*dt v-δ*B T (v-dt v • T):=by
  intro W B
  let h:=v-dt v • T
  have horizontal:dt h=0:=by
    change dt (v-dt v • T)=0
    rw [map_sub,map_smul,own,smul_eq_mul,mul_one,sub_self]
  have mix:B T h=G T h/(1+G T T):=(kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock G T dt δ dz qz own h h horizontal horizontal (sym h T)).2.1
  have wt:W T=1-δ:=by
    change -(δ/(1+G T T))*G T T+(1-δ/(1+G T T))*dt T=_
    rw [own,mul_one]
    field_simp [qz] <;> ring
  have wh:W h= -δ*B T h:=by
    change -(δ/(1+G T T))*G T h+(1-δ/(1+G T T))*dt h=_
    rw [horizontal,mul_zero,add_zero,mix]
    ring
  have split:v=h+dt v • T:=(sub_add_cancel v (dt v • T)).symm
  calc W v=W (h+dt v • T):=congrArg W split
       _=(1-δ)*dt v-δ*B T h:=by rw [map_add,map_smul,wh,wt,smul_eq_mul];ring

theorem kn_actual_the_physical_unit_mass_polar_velocity_of_the_true_transformed_metric_has_the_Kerr_primitive_and_the_full_original_Kerr_metric_without_an_additional_primitive_or_inverse_metric_reading
    (G:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (j:Inverse.V4→ₗ[ℝ]E) (r a θ φ N:ℝ) (rp:0<r) (np:0<N)
    (sym:∀u v:E,G u v=G v u) (qz:1+G T T≠0) (time:j Inverse.station=T)
    (clock:∀v:Inverse.V4,dt (j v)=v 0):
    let δ:=Dscale r a (Real.cos θ)
    let W:=knActualOriginalSectionPrimitiveCLM G T dt δ
    let B:=knActualOriginalSectionTransformedMetricCLM G T dt δ
    (∀v w,B (j v) (j w)= -N^2*v 0*w 0+(v 1/N)*(w 1/N)+
      dot3 (actualRoundCylAngularVelocity a θ φ v) (actualRoundCylAngularVelocity a θ φ w)) →
      (∀v,W (j v)=fiberW r a (Real.cos θ) (Real.sin θ) v) ∧
      (∀v,j (invCylinder r a (Real.cos θ) (Real.sin θ) v)=j v-W (j v) • T) ∧
      ∀v w,G (j v) (j w)=knMetric (N^2) r a (Real.cos θ) (Real.sin θ) v w:=by
  intro δ W B cyl
  let t:=Inverse.station
  let s:=Real.sin θ
  let c:=Real.cos θ
  have pos:0<δ:=inv_pos.mpr (sigma_pos rp)
  have dtT:dt T=1:=by rw [←time,clock];rfl
  have con:=actual_round_transformed_metric_reads_cylinder N a θ φ (fun v w=>B (j v) (j w)) cyl
  have wform(v:Inverse.V4):W (j v)=fiberW r a c s v:=by
    have row:=kn_actual_the_true_adapted_primitive_of_any_original_spacetime_rank_is_computed_by_its_transformed_metric_on_the_one_horizontal_part_of_each_genuine_velocity G T dt δ pos.ne' qz dtT sym (j v)
    have mixed:B T (j v-v 0 • T)= -a*s^2*v 3:=by
      rw [←time,map_sub,map_smul,smul_eq_mul,con,con]
      change cylinderMetric (N^2) a s t v-v 0*cylinderMetric (N^2) a s t t=_
      simp [t,Inverse.station,cylinderMetric]
      ring
    change W (j v)=(1-δ)*(v 0)+(δ*a*s^2)*(v 3)
    change W (j v)=(1-δ)*dt (j v)-δ*B T (j v-dt (j v) • T) at row
    rw [row,clock,mixed];ring
  refine ⟨wform,?_,?_⟩
  · intro v
    change j (v-fiberW r a c s v • t)=_
    rw [map_sub,map_smul,←wform,time]
  · apply actual_original_metric_after_inverse (sq_pos_of_pos np) rp (Real.sin_sq_add_cos_sq θ)
    intro v w
    have app(x:Inverse.V4):j (rankOne t (fiberW r a c s) δ x)=knActualOriginalSectionRankCLM T W δ (j x):=by
      change j (x+(fiberW r a c s x/δ) • t)=j x+(δ⁻¹*W (j x)) • T
      rw [map_add,map_smul,time,←wform,div_eq_mul_inv,mul_comm (W (j x)) δ⁻¹]
    rw [←con,app,app]
    rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_physical_unit_mass_polar_velocity_of_the_true_transformed_metric_has_the_Kerr_primitive_and_the_full_original_Kerr_metric_without_an_additional_primitive_or_inverse_metric_reading
