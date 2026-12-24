import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_WIDTHS_AND_CAUSAL_PRICES_R2
import TOD2_REALIZATION_MP_ACTUAL_SAME_NATIVE_COLLAR_BLENDED_OBSERVER_R4
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_OVERLAP_CARTESIAN_DIFFERENTIAL_R4

/-! The one original Cartesian future direction is a finite
sum of mutually exclusive changes. Its true original Jacobian
agrees with the actual signed observer at every source point,
including where the native angular axes degenerate. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def mpActualOriginalExteriorRadius (P:MPCenters k) (i:Fin k) (x:P.actualMPExteriorOpen) : ℝ :=
  mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection x.val)

def mpActualOriginalExteriorObserverCorrection (P:MPCenters k)
    (B:OriginalMPFiniteIngoingData P) (i:Fin k) (x:P.actualMPExteriorOpen) : E :=
  let r:=P.mpActualOriginalExteriorRadius i x
  let n:=r⁻¹ • (normMPNativeSpatialProjection x.val-P.center i)
  let s:=originalMPNativeObserverBump (B.width i) r
  s • actualMPAssembleCartesian (B.clock i+(P.mass i/r+P.actualMPRegularBase i)^2-1,-n)

def mpActualOriginalExteriorBlendedObserver (P:MPCenters k)
    (B:OriginalMPFiniteIngoingData P) (x:P.actualMPExteriorOpen) : TVec x :=
  eAxis 0+∑i:Fin k,P.mpActualOriginalExteriorObserverCorrection B i x

theorem mp_actual_original_same_exterior_union_observer_continuous
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    ContinuousDirection (P.mpActualOriginalExteriorBlendedObserver B) := by
  let X:=P.actualMPExteriorOpen
  let V:=P.mpActualOriginalExteriorBlendedObserver B
  have pos (i:Fin k) (x:X):0<P.mpActualOriginalExteriorRadius i x :=
    (norm_MP_actual_ambient_radius_smooth_away _ _ (P.actual_mp_exterior_in_original_spatial_model x i)).2
  have C (i:Fin k):Continuous (P.mpActualOriginalExteriorObserverCorrection B i) := by
    let y:=fun x:X=>normMPNativeSpatialProjection x.val
    let r:=P.mpActualOriginalExteriorRadius i
    have yC:Continuous y:=normMPNativeSpatialProjection.continuous.comp continuous_subtype_val
    have rC:Continuous r:=(mp_actual_physical_center_radius_continuous _).comp yC
    have nC : Continuous (fun x:X=>(r x)⁻¹ • (y x-P.center i)) :=
      (rC.inv₀ (fun x=>(pos i x).ne')).smul (yC.sub (continuous_const (y:=P.center i)))
    have sC := ((mp_actual_original_observer_bump_pays_both_true_plateaux (B.width i) (B.width_pos i)).1.continuous).comp rC
    have TC : Continuous (fun x:X=>B.clock i+(P.mass i/r x+P.actualMPRegularBase i)^2-1) :=
      (continuous_const.add (((continuous_const.div rC (fun x=>(pos i x).ne')).add continuous_const).pow 2)).sub continuous_const
    exact sC.smul (actual_mp_assemble_cartesian_is_continuous.comp (TC.prodMk nC.neg))
  have R : Continuous (fun x:X=>(V x:E)) :=
    continuous_const.add (continuous_finsetSum _ (fun i _=>C i))
  intro p
  let e:=extChartAt STModel p
  have Q := R.comp_continuousOn (continuousOn_extChartAt_symm (I:=STModel) p)
  apply Q.congr
  intro z _
  have h : (e:X→E)=Subtype.val:=funext (actual_euclidean_open_subtype_forward_reads_the_original_value X p)
  have D := congrArg (fun e₀:X→E=>(show E→L[ℝ]E from mfderiv STModel STModel e₀ (e.symm z))) h
  exact (congrArg (fun L:E→L[ℝ]E=>L (V (e.symm z))) D).trans
    (actual_euclidean_open_subtype_inclusion_derivative_is_true_identity X (e.symm z) _)

theorem mp_actual_original_exterior_blend_reads_selected_native_piece
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P)
    (i:Fin k) (x:P.actualMPExteriorOpen) (H:P.mpActualOriginalExteriorRadius i x<B.width i) :
    P.mpActualOriginalExteriorBlendedObserver B x=eAxis 0+P.mpActualOriginalExteriorObserverCorrection B i x := by
  have zero (j:Fin k) (J:j≠i) : P.mpActualOriginalExteriorObserverCorrection B j x=0 := by
    have D := P.mp_actual_original_attachment_open_targets_pairwise_disjoint
      B.maxWidth B.center_sep B.width B.width_le i j (Ne.symm J)
    have C : B.width j≤P.mpActualOriginalExteriorRadius j x := by
      by_contra! N
      exact Set.disjoint_left.mp D H N
    have L : 2*B.width j/3≤P.mpActualOriginalExteriorRadius j x :=
      (show 2*B.width j/3≤B.width j by linarith only [(B.width_pos j).le]).trans C
    have s := (mp_actual_original_observer_bump_pays_both_true_plateaux (B.width j) (B.width_pos j)).2.2.2 _ L
    change originalMPNativeObserverBump (B.width j) (P.mpActualOriginalExteriorRadius j x) •
      actualMPAssembleCartesian
        (B.clock j+(P.mass j/P.mpActualOriginalExteriorRadius j x+P.actualMPRegularBase j)^2-1,
          -((P.mpActualOriginalExteriorRadius j x)⁻¹ • (normMPNativeSpatialProjection x.val-P.center j)))=0
    rw [s,zero_smul]
  unfold mpActualOriginalExteriorBlendedObserver
  rw [Finset.sum_eq_single i (fun j _ J=>zero j J) (fun X=>(X (Finset.mem_univ i)).elim)]

theorem mp_actual_original_exterior_blend_off_all_patches_is_stationary
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (x:P.actualMPExteriorOpen)
    (H:∀i,B.width i≤P.mpActualOriginalExteriorRadius i x) :
    P.mpActualOriginalExteriorBlendedObserver B x=P.actualMPManifoldExteriorObserver x := by
  have Z (i:Fin k) : P.mpActualOriginalExteriorObserverCorrection B i x=0 := by
    have L : 2*B.width i/3≤P.mpActualOriginalExteriorRadius i x :=
      (show 2*B.width i/3≤B.width i by linarith only [(B.width_pos i).le]).trans (H i)
    have s := (mp_actual_original_observer_bump_pays_both_true_plateaux (B.width i) (B.width_pos i)).2.2.2 _ L
    change originalMPNativeObserverBump (B.width i) (P.mpActualOriginalExteriorRadius i x) •
      actualMPAssembleCartesian
        (B.clock i+(P.mass i/P.mpActualOriginalExteriorRadius i x+P.actualMPRegularBase i)^2-1,
          -((P.mpActualOriginalExteriorRadius i x)⁻¹ • (normMPNativeSpatialProjection x.val-P.center i)))=0
    rw [s,zero_smul]
  change (eAxis 0+∑i:Fin k,P.mpActualOriginalExteriorObserverCorrection B i x:E)=eAxis 0
  simp only [Z,Finset.sum_const_zero,add_zero]

theorem mp_actual_original_single_observer_overlap_genuine_tangent
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (i:Fin k) :
    let U:=knSignedOpenRadial (-(B.width i)) (B.width i)
    let X:=MPActualSignedCollar (B.width i)
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let e:=B.transitions P i
    ∀x∈e.source,mfderiv STModel STModel e x (originalMPNativeCollarBlendedObserver (B.width i) (B.clock i) x)=
       P.mpActualOriginalExteriorBlendedObserver B (e x) := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let e:=B.transitions P i
  change ∀x∈e.source,_
  intro x X₀
  let r:=x.2.1.val
  let m:=x.2.2.val
  let y:=e x
  let s:=originalMPNativeObserverBump (B.width i) r
  let V:=originalMPNativeCollarBlendedObserver (B.width i) (B.clock i) x
  have rp : 0<r:=X₀
  have R := P.mp_actual_signed_exterior_transition_reads_same_physical_radius i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x X₀
  have Y : P.mpActualOriginalExteriorRadius i y=r:=R
  have hY : P.mpActualOriginalExteriorRadius i y<B.width i:=Y.symm ▸ x.2.1.property.2
  have blow := P.mp_actual_signed_exterior_transition_reads_same_forward_physical_point i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x X₀
  change (e x).val=_ at blow
  have vec : r⁻¹ • (normMPNativeSpatialProjection y.val-P.center i)=m := by
    change r⁻¹ • (normMPNativeSpatialProjection (e x).val-P.center i)=m
    rw [blow,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).2]
    unfold actualMPBlowupPosition
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
  have slot := (mp_actual_native_blended_observer_has_same_continuity_and_true_rows
    (B.width i) (B.clock i) (B.width_pos i)).2 x
  have L := P.mp_actual_original_collar_overlap_has_same_true_Cartesian_tangent i 1 (B.width i)
    (B.width_pos i) B.polarAnchor (B.positiveSep P i) x X₀ V
  rw [slot] at L
  let a := fun u:E=>(axisRead 0 u,normMPNativeSpatialProjection u)
  have Ax (u v:E) (H:a u=a v):u=v := by
    rw [←actual_mp_assemble_cartesian_recovers_same_original_point u,
      ←actual_mp_assemble_cartesian_recovers_same_original_point v]
    exact congrArg actualMPAssembleCartesian H
  apply Ax
  rw [P.mp_actual_original_exterior_blend_reads_selected_native_piece B i y hY]
  exact L.trans (by
    unfold a mpActualOriginalExteriorObserverCorrection
    dsimp only
    rw [Y,vec]
    refine Prod.ext ?_ ?_
    · rw [map_add,map_smul,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).1]
      have E₀:axisRead 0 (eAxis 0)=1:=by simp [axisRead,eAxis]
      rw [E₀]
      change 1+s*(B.clock i-1)-1*(P.mass i/r+P.actualMPRegularBase i)^2*(-s)=
        1+s*(B.clock i+(P.mass i/r+P.actualMPRegularBase i)^2-1)
      ring
    · change (P.mpActualPhysicalSingularClockShiftVelocity i 1 r m ((1+s*(B.clock i-1),-s),0)).2=
        normMPNativeSpatialProjection ((eAxis 0:E)+s • actualMPAssembleCartesian
          (B.clock i+(P.mass i/r+P.actualMPRegularBase i)^2-1,-m))
      rw [map_add,map_smul,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).2,
        (norm_MP_native_spatial_projection_axes 0).1,zero_add]
      change (-s) • m+r • (0:Spatial)=s • (-m)
      rw [smul_zero,add_zero,neg_smul,smul_neg])

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_same_exterior_union_observer_continuous
#print axioms EMClassification.MPCenters.mp_actual_original_exterior_blend_reads_selected_native_piece
#print axioms EMClassification.MPCenters.mp_actual_original_exterior_blend_off_all_patches_is_stationary
#print axioms EMClassification.MPCenters.mp_actual_original_single_observer_overlap_genuine_tangent
