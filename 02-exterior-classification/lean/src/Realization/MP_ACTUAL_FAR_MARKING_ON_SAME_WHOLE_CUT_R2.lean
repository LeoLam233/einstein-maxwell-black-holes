import TOD2_REALIZATION_MP_ACTUAL_FAR_MARKED_CUT_AND_STATIONARY_TAIL_R2
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_ONE_PHYSICAL_CARTESIAN_GRAPH_R2
import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4

/-! At the same marked MP end the true cut agrees exactly with
the original Cartesian flat-time cut. There is a single finite
radius beyond the native cutoff sites. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1240000
variable {k:ℕ}

theorem mp_actual_far_marking_lies_in_its_same_original_spacelike_clock_level
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (fallback:Space (B.transitions P)) :
    ∃R>0, (∀i:Fin k,‖(WithLp.toLp 2 (P.center i):SpaceModel)‖≤R)∧
      ∀x:SpaceModel,R<‖x‖→
        P.mpActualOriginalMarkedFarCutMap B fallback x∈
          exteriorIncl (B.transitions P) '' {y:P.actualMPExteriorOpen|D.nativeClock P B y=0} := by
  let y:=fun i:Fin k=>(WithLp.toLp 2 (P.center i):SpaceModel)
  let z:=fun i:Fin k=>‖y i‖+2*D.cutWidth i
  have Z0 (i:Fin k):0≤z i:=add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (D.width_pos i).le)
  let R:=1+∑i:Fin k,z i
  have R0:0<R:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _=>Z0 i))
  have Rz (i:Fin k):z i≤R:=by
    have u:=Finset.single_le_sum (f:=z) (fun j _=>Z0 j) (Finset.mem_univ i)
    dsimp only [R]
    linarith only [u]
  have RY (i:Fin k):‖y i‖≤R:=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (D.width_pos i).le)).trans (Rz i)
  refine ⟨R,R0,RY,?_⟩
  intro x X
  have A (i:Fin k):WithLp.ofLp x≠P.center i:=by
    intro E
    have J:x=y i:=congrArg (fun t:Spatial=>(WithLp.toLp 2 t:SpaceModel)) E
    exact (not_lt_of_ge (J.symm ▸ RY i)) X
  let q:P.Exterior:=⟨WithLp.ofLp x,A⟩
  let w:=P.mpActualOriginalNativeCartesianStationaryProduct (0,q)
  have Y : normMPNativeSpatialProjection w.val=q.val:=
    (actual_mp_assemble_cartesian_reads_both_true_coordinates (0,q.val)).2
  have L (i:Fin k):2*D.cutWidth i≤P.mpActualOriginalExteriorRadius i w := by
    have N : ‖x‖≤‖x-y i‖+‖y i‖ := by
      calc
        ‖x‖=‖(x-y i)+y i‖:=congrArg norm (sub_add_cancel x (y i)).symm
        _≤‖x-y i‖+‖y i‖:=norm_add_le _ _
    have xW : 2*D.cutWidth i≤‖x-y i‖ := by
      have M:‖y i‖+2*D.cutWidth i≤R:=Rz i
      linarith only [N,M,X]
    have H : mpActualAmbientRadius (P.center i) (WithLp.ofLp x)=‖x-y i‖ := by
      unfold mpActualAmbientRadius
      have E:=kn_actual_native_direction_dot_from_euclidean_sphere_norm (x-y i)
      change spatialDot (WithLp.ofLp x-P.center i) (WithLp.ofLp x-P.center i)=‖x-y i‖^2 at E
      rw [E,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    change 2*D.cutWidth i≤mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection w.val)
    rw [Y]
    exact H.symm ▸ xW
  have Z := D.nativeClock_off_all_supports P B w L
  have T : axisRead 0 w.val=0:=(actual_mp_assemble_cartesian_reads_both_true_coordinates (0,q.val)).1
  exact ⟨w,Z.trans T,(P.mp_actual_original_far_cut_map_reads_marked_physical_point B fallback x A).symm⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_far_marking_lies_in_its_same_original_spacelike_clock_level
