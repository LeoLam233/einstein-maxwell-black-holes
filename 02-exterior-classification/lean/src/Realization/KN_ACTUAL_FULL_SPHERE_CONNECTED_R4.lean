import TOD2_REALIZATION_KN_ACTUAL_NATIVE_PRODUCT_COMPACT_CLOCK_SLAB_R2
import TOD2_REALIZATION_ACTUAL_MP_PUNCTURE_BALL_PRECONNECTED_R2

/-! The actual full KN sphere of coordinate directions is the
complete connected Euclidean unit sphere, not the polar cylinder. -/
namespace EMClassification.KNConverse
open Set Function Metric TopologicalSpace
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000

theorem kn_actual_native_direction_dot_from_euclidean_sphere_norm (x:SpaceModel) :
    spatialDot (WithLp.ofLp x) (WithLp.ofLp x)=‖x‖^2 := by
  have H : 0≤∑i:Fin 3,‖x i‖^2:=Finset.sum_nonneg (fun i _=>sq_nonneg (‖x i‖))
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt H]
  unfold spatialDot
  exact Finset.sum_congr rfl (fun i _=>by
    change x i*x i=‖x i‖^2
    rw [Real.norm_eq_abs,sq_abs,pow_two])

def knActualNativeSphereHomeomorph : KNUnitDirection≃ₜsphere (0:SpaceModel) 1 where
  toFun n:=⟨WithLp.toLp 2 n.val,by
    have E:=kn_actual_native_direction_dot_from_euclidean_sphere_norm (WithLp.toLp 2 n.val)
    change spatialDot n.val n.val=‖(WithLp.toLp 2 n.val:SpaceModel)‖^2 at E
    rw [n.property] at E
    change dist (WithLp.toLp 2 n.val:SpaceModel) 0=1
    rw [dist_zero_right]
    nlinarith only [E,norm_nonneg (WithLp.toLp 2 n.val:SpaceModel)]⟩
  invFun n:=⟨WithLp.ofLp n.val,by
    have X:n.val∈sphere (0:SpaceModel) 1:=n.property
    rw [Metric.mem_sphere,dist_zero_right] at X
    rw [kn_actual_native_direction_dot_from_euclidean_sphere_norm,X,one_pow]⟩
  left_inv _:=Subtype.ext rfl
  right_inv _:=Subtype.ext rfl
  continuous_toFun:=by
    let J:Spatial≃L[ℝ] SpaceModel:=(WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv
    exact (J.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=by
    let J:SpaceModel≃L[ℝ]Spatial:=(WithLp.linearEquiv 2 ℝ Spatial).toContinuousLinearEquiv
    exact (J.continuous.comp continuous_subtype_val).subtype_mk _

theorem kn_actual_native_unit_direction_is_connected : ConnectedSpace KNUnitDirection := by
  have rk : 1 < Module.rank ℝ SpaceModel := by
    rw [←Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  let _ : PreconnectedSpace (sphere (0:SpaceModel) 1):=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rk 0 1)
  have R := isPreconnected_range knActualNativeSphereHomeomorph.symm.continuous
  have E : range (knActualNativeSphereHomeomorph.symm : sphere (0:SpaceModel) 1→KNUnitDirection)=univ :=
    eq_univ_of_forall (fun y=>knActualNativeSphereHomeomorph.symm.surjective y)
  rw [E] at R
  let N:KNUnitDirection:=⟨![0,0,1],by norm_num [spatialDot,Fin.sum_univ_three]⟩
  exact { toPreconnectedSpace := ⟨R⟩, toNonempty := ⟨N⟩ }

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knActualNativeSphereHomeomorph
#print axioms EMClassification.KNConverse.kn_actual_native_unit_direction_is_connected
