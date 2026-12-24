import TOD2_REALIZATION_MP_ACTUAL_WHOLE_GLUED_COMPLETE_STATIONARY_FLOW_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_GLUED_DOC_FROM_COFINAL_ACTUAL_TAIL_OWNS_D
import TOD2_MP_TRUE_CAUSAL_COMPACT_SPEED_R5

/-! The original standard Cartesian AF marking and its exact
stationary saturation. Extending the map within the discarded
compact region does not enter either end or DOC computation. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace ConverseGlue KNConverse
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1230000
variable {k:ℕ}

def mpActualOriginalMarkedFarCutMap
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (fallback:Space (B.transitions P))
    (x:SpaceModel) : Space (B.transitions P) := by
  classical
  exact if H:∀i,WithLp.ofLp x≠P.center i then
    exteriorIncl (B.transitions P) (P.mpActualOriginalNativeCartesianStationaryProduct
      (0,⟨WithLp.ofLp x,H⟩)) else fallback

theorem mp_actual_original_far_cut_map_reads_marked_physical_point
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (fallback:Space (B.transitions P))
    (x:SpaceModel) (H:∀i,WithLp.ofLp x≠P.center i) :
    P.mpActualOriginalMarkedFarCutMap B fallback x=
    exteriorIncl (B.transitions P) (P.mpActualOriginalNativeCartesianStationaryProduct (0,⟨WithLp.ofLp x,H⟩)) := by
  unfold mpActualOriginalMarkedFarCutMap
  rw [dite_eq_left H]

theorem mp_actual_original_far_marked_end_gives_cofinal_same_stationary_saturation
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (fallback:Space (B.transitions P)) (R:ℝ)
    (outer:∀i,‖(WithLp.toLp 2 (P.center i):SpaceModel)‖≤R) :
    let e:=B.transitions P
    let F:=P.mpActualOriginalMarkedFarCutMap B fallback
    let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
    let A:=endTail F R
    A⊆range (exteriorIncl e)∧
    exteriorIncl e '' {z:P.actualMPExteriorOpen|R<‖normMPNativeSpatialProjection z.val‖}⊆saturation φ A := by
  intro e F φ A
  have avoid (x:SpaceModel) (X:R<‖x‖) (i:Fin k):WithLp.ofLp x≠P.center i := by
    intro E
    have T : x=(WithLp.toLp 2 (P.center i):SpaceModel) :=
      congrArg (fun y:Spatial=>(WithLp.toLp 2 y:SpaceModel)) E
    rw [T] at X
    exact (not_lt_of_ge (outer i)) X
  constructor
  · rintro z ⟨x,X,rfl⟩
    have E : F x=exteriorIncl e (P.mpActualOriginalNativeCartesianStationaryProduct
        (0,⟨WithLp.ofLp x,avoid x X⟩)):=P.mp_actual_original_far_cut_map_reads_marked_physical_point B fallback x (avoid x X)
    rw [E]
    exact mem_range_self _
  · rintro z ⟨y,Y,rfl⟩
    let x:= (P.mpActualOriginalNativeCartesianStationaryProduct).symm y
    let w:SpaceModel:=WithLp.toLp 2 x.2.val
    have Y₀ : R<‖x.2.val‖:=Y
    have Wa : ‖x.2.val‖≤‖w‖ := by
      refine (norm_mp_physical_coordinate_sup_le_Euclidean x.2.val).trans_eq ?_
      unfold normMPEuclidean
      rw [EuclideanSpace.norm_eq]
      congr 1
      unfold spatialDot
      apply Finset.sum_congr rfl
      intro j _
      change x.2.val j*x.2.val j=‖x.2.val j‖^2
      rw [Real.norm_eq_abs,sq_abs,pow_two]
    have Wr : R<‖w‖:=Y₀.trans_le Wa
    have y₀ : (⟨WithLp.ofLp w,avoid w Wr⟩:P.Exterior)=x.2:=Subtype.ext rfl
    have E₀ : F w=exteriorIncl e (P.mpActualOriginalNativeCartesianStationaryProduct (0,x.2)) := by
      have E : F w=exteriorIncl e (P.mpActualOriginalNativeCartesianStationaryProduct
          (0,⟨WithLp.ofLp w,avoid w Wr⟩)):=P.mp_actual_original_far_cut_map_reads_marked_physical_point B fallback w (avoid w Wr)
      rw [E,y₀]
    refine ⟨x.1,F w,⟨w,Wr,rfl⟩,?_⟩
    rw [E₀]
    have A₀:=P.mp_actual_original_glued_stationary_flow_reads_cartesian_product B x.1 (0,x.2)
    change φ.eval x.1 (exteriorIncl e (P.mpActualOriginalNativeCartesianStationaryProduct (0,x.2)))=
      exteriorIncl e (P.mpActualOriginalNativeCartesianStationaryProduct (x.1+0,x.2)) at A₀
    rw [add_zero] at A₀
    exact A₀.trans (congrArg (exteriorIncl e) (P.mpActualOriginalNativeCartesianStationaryProduct.apply_symm_apply y))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_far_cut_map_reads_marked_physical_point
#print axioms EMClassification.MPCenters.mp_actual_original_far_marked_end_gives_cofinal_same_stationary_saturation
