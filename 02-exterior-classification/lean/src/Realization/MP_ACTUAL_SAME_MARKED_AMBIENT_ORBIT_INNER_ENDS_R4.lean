import TOD2_REALIZATION_MP_ACTUAL_SPATIAL_AND_TRUE_STATIONARY_ORBIT_ENDS_R4
import TOD2_REALIZATION_ACTUAL_OPEN_EMBEDDING_RANGE_HOMEOMORPH_R3
import integration_tod3.RecoveryActualGreenSphereFamilies
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_NATIVE_STATIONARY_CARTESIAN_PRODUCT
import TOD2_REALIZATION_ACTUAL_MARKED_ORBIT_END_CO_FINAL_TRANSPORT
import TOD2_REALIZATION_MP_ACTUAL_FAR_MARKED_CUT_AND_STATIONARY_TAIL_R2

/-! The exterior orbit end distinguished by the actual cut end is
the single original outer label, hence every remaining end is one
and only one original MP pole. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace Metric ConverseGlue KNConverse Tod3.Recovery
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1570000
variable {k:ℕ}

theorem mp_actual_original_glued_stationary_ends_keep_same_marked_outer_and_inner_poles
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (ι:SpaceModel→Space (B.transitions P))
    (R₀:ℝ) (M:∀x:SpaceModel,R₀<‖x‖→∃w:P.Exterior,w.val=WithLp.ofLp x∧
      ι x=exteriorIncl (B.transitions P) (P.mpActualOriginalNativeCartesianStationaryProduct (0,w))) :
    let e:=B.transitions P
    let D:=range (exteriorIncl e)
    let φ:=P.mpActualOriginalNativeGluedStationaryFlow B
    ∃out:TopologicalEnd (OrbitSpace φ D),IsDistinguishedOrbitEnd φ D ι out∧
      Nonempty (Fin k≃InnerEnds φ D out) := by
  intro e D φ
  let f:=exteriorIncl e
  let A:=P.mpActualOriginalNativeCartesianStationaryProduct
  let B₀:=originalActualOpenEmbeddingRangeHomeomorph f (original_exterior_openEmbedding e)
  let C:=A.trans B₀
  have CS (t:ℝ) (x:ℝ×P.Exterior) :
      φ.eval t (C x).val=(C (t+x.1,x.2)).val:=by
    change f (P.mpActualNativeCartesianTimeTranslation t (A x))=f (A (t+x.1,x.2))
    exact congrArg f (P.mp_actual_original_native_product_true_time_action t x)
  let p:=mpOriginalFullSpatialCLE∘P.center
  let Z:=P.mpOriginalExteriorSameSpatialPuncturesHomeomorph
  let L:OrbitSpace φ D≃ₜActualMPOriginalCartesianPunctures p:=
    (actualOriginalStationaryProductOrbitHomeomorph φ D C CS).trans Z
  have inj : Injective p:=mpOriginalFullSpatialCLE.injective.comp (fun _ _ V=>P.distinct V)
  obtain ⟨d,d0,Sep⟩:=actual_MP_finite_center_separation p inj
  let R:=1+∑i:Fin k,(‖p i‖+d)
  have NN (i:Fin k):0≤‖p i‖+d:=add_nonneg (norm_nonneg _) d0.le
  have Rb : 0≤R:=add_nonneg zero_le_one (Finset.sum_nonneg (fun i _=>NN i))
  have Bf (i:Fin k):‖p i‖+d≤R:=by
    have H:=Finset.single_le_sum (f:=fun i:Fin k=>‖p i‖+d) (fun j _=>NN j) (Finset.mem_univ i)
    dsimp [R]
    linarith only [H]
  obtain ⟨T,Tf⟩:=actual_MP_original_Cartesian_outer_label_in_every_true_compact_end_side p R d Rb d0 Bf
    (fun i j N=>(show 2*d≤8*d by linarith only [d0]).trans (Sep i j N))
  let E₀:=actualOriginalEndUnderNativeHomeo L.symm (T none)
  refine ⟨E₀,?_,actual_native_orbit_inner_ends_are_original_nonouter_labels φ D L T⟩
  apply actual_native_orbit_end_same_far_map_is_distinguished
  intro K
  obtain ⟨r,rK⟩:=Tf K
  refine ⟨max R₀ r,fun x X=>?_⟩
  obtain ⟨w,W,J⟩:=M x ((le_max_left _ _).trans_lt X)
  let s:D:=C (0,w)
  have E:s.val=ι x:=J.symm
  have Q:ι x∈D:=E ▸ s.property
  refine ⟨Q,?_⟩
  have E' : (⟨ι x,Q⟩:D)=s:=Subtype.ext E.symm
  rw [E']
  have V : (Z w).val=x:=congrArg (fun z:Spatial=>(WithLp.toLp 2 z:SpaceModel)) W
  have vk:r<‖(Z w).val‖:=V.symm ▸ (le_max_right _ _).trans_lt X
  have ou : L (Quotient.mk (orbitSetoid φ D) s)=Z w:=by
    change Z ((C.symm (C (0,w))).2)=Z w
    rw [C.symm_apply_apply]
  rw [ou]
  exact rK (Z w) vk

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_glued_stationary_ends_keep_same_marked_outer_and_inner_poles
