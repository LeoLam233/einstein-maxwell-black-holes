import TOD2_REALIZATION_ACTUAL_CUT_COMPACT_SIGNED_CLOSED_RADIAL_PATCH_R2
import TOD2_REALIZATION_ACTUAL_MP_CARTESIAN_COMPACT_CO_FINAL_CORE_R4
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_SMOOTH_EUCLIDEAN_GRAPH_R3
import TOD2_REALIZATION_MP_ACTUAL_CUT_AMBIENT_CLOSURE_TRUE_CLOSED_RADIAL_GRAPH_R3
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_EXTERIOR_TRANSITION_READS_NATIVE_BOTH_R2
import TOD2_REALIZATION_KN_ACTUAL_FULL_SPHERE_CONNECTED_R4

/-! Original finite MP closure = one compact truncated cut plus
one actual selected Euclidean tail. Inner pole limits are placed in
their genuine signed half graphs, not put into the exterior domain. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace Metric ConverseGlue KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1720000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem OriginalMPFiniteCutData.exact_true_closure_compact_part_and_one_same_cut_end
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B) (c R:ℝ) :
    let e:=B.transitions P
    let S:=P.mpActualEuclideanCutOpen
    let j:=exteriorIncl e∘(D.nativeCutGraphOnSameSpatial P B c∘P.mpActualEuclideanCutSourceEquivalence.symm)
    ∃K:Set (Space e),IsCompact K∧closure (range j)=K∪j '' {x:S|R<‖x.val‖} := by
  intro e S j
  let f:=exteriorIncl e
  let q:=D.nativeCutGraphOnSameSpatial P B c∘P.mpActualEuclideanCutSourceEquivalence.symm
  let s:Set (Space e):=range j
  let Z:=closure s
  let U:Set P.actualMPExteriorOpen:={x|D.nativeClock P B x=c}
  have F:=original_exterior_openEmbedding e
  obtain ⟨Qs,_,_,Qu⟩:=D.nativeCutEuclideanGraph_is_smooth_immersed_and_same_level P B c
  have Jc : Continuous j:=F.continuous.comp Qs.continuous
  have J : s=f '' U:=by rw [show s=range (f∘q) from rfl,range_comp,Qu]
  have Q : f ⁻¹' Z=U:=by
    change f ⁻¹' closure s=U
    rw [J]
    exact F.isOpenMap.preimage_closure_image F.injective F.continuous U
      (isClosed_eq (D.nativeClock_smooth P B).continuous continuous_const)
  have IN : Z∩range f=s:=by rw [←image_preimage_eq_inter_range,Q,J]
  have rr (i:Fin k):0<D.cutWidth i:=D.width_pos i
  let w:=fun i:Fin k=>D.cutWidth i/2
  have w0 (i:Fin k):0<w i:=half_pos (rr i)
  have wW (i:Fin k):w i<D.cutWidth i:=half_lt_self (rr i)
  have L₀ (i:Fin k):0+D.cutWidth i≤B.width i:=by
    rw [zero_add]
    exact (by linarith only [rr i] : D.cutWidth i≤2*D.cutWidth i).trans (D.support_inside i).le
  let _ : CompactSpace KNUnitDirection:=original_actual_unit_sphere_is_compact
  choose a A using (fun i:Fin k=>D.nativeAmbientClosure_is_same_closed_signed_graphed_cut P B i c)
  have A₀ (i:Fin k) (x:MPActualSignedCollar (B.width i)) (X:x.2.1.val<0+D.cutWidth i) :
      collarIncl e i x∈Z↔0≤x.2.1.val∧x.1=a i+D.cutC i*(x.2.1.val-0) := by
    change collarIncl e i x∈closure s↔_
    rw [J]
    simpa only [sub_zero,zero_add] using A i x (by simpa only [zero_add] using X)
  have KK (i:Fin k) := original_actual_cut_closed_radial_patch_compact_in_its_same_signed_collar
    (S:=KNUnitDirection) (-(B.width i)) (B.width i) 0 (D.cutWidth i) (w i) (a i) (D.cutC i)
    (neg_neg_of_pos (B.width_pos i)) (L₀ i) (wW i) (collarIncl e i)
    (original_collar_openEmbedding e i).continuous Z (A₀ i)
  choose K KC KZ Kall using KK
  let p:=mpOriginalFullSpatialCLE∘P.center
  let N:Set S:={x:S|‖x.val‖≤R∧∀i,w i≤dist x.val (p i)}
  have Nc : IsCompact N:=by
    let A:Set SpaceModel:={x|‖x‖≤R∧∀i,w i≤dist x (p i)}
    have B₀ : A⊆closedBall (0:SpaceModel) R:=fun x X=>by simpa only [mem_closedBall,dist_zero_right] using X.1
    have C₀ : IsClosed A:=by
      change IsClosed {x:SpaceModel|‖x‖≤R∧∀i,w i≤dist x (p i)}
      rw [show {x:SpaceModel|‖x‖≤R∧∀i,w i≤dist x (p i)}=
        {x:SpaceModel|‖x‖≤R}∩⋂i,{x:SpaceModel|w i≤dist x (p i)} from by ext x; simp]
      exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_id.dist continuous_const)))
    have V : (Subtype.val:S→SpaceModel) '' N=A:=by
      ext x
      constructor
      · rintro ⟨z,Rz,rfl⟩
        exact Rz
      · intro X
        have valid : x∈S:=by
          intro i I
          have W:=X.2 i
          rw [show x=p i from I,dist_self] at W
          exact (not_le_of_gt (w0 i)) W
        exact ⟨⟨x,valid⟩,X,rfl⟩
    exact IsEmbedding.subtypeVal.isCompact_iff.mpr
      (V.symm ▸ (isCompact_closedBall (0:SpaceModel) R).of_isClosed_subset C₀ B₀)
  let K₀:=j '' N∪⋃i,K i
  have K0c : IsCompact K₀:=(Nc.image Jc).union (isCompact_iUnion KC)
  refine ⟨K₀,K0c,Subset.antisymm ?_ ?_⟩
  · intro m M
    by_cases X:m∈range f
    · obtain ⟨x,rfl⟩:m∈range j:=by rw [←show Z∩range f=range j from IN]; exact ⟨M,X⟩
      by_cases XR:R<‖x.val‖
      · exact Or.inr ⟨x,XR,rfl⟩
      · left
        by_cases B₀:∀i,w i≤dist x.val (p i)
        · exact Or.inl ⟨x,⟨le_of_not_gt XR,B₀⟩,rfl⟩
        · push Not at B₀
          obtain ⟨i,I⟩:=B₀
          let z:=q x
          have dx : P.mpActualOriginalExteriorRadius i z=dist x.val (p i):=by
            change mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection z.val)=_
            have r : normMPNativeSpatialProjection z.val=WithLp.ofLp x.val:=(actual_mp_assemble_cartesian_reads_both_true_coordinates _).2
            rw [r,dist_eq_norm]
            have G:=kn_actual_native_direction_dot_from_euclidean_sphere_norm (x.val-p i)
            change spatialDot (WithLp.ofLp x.val-P.center i) (WithLp.ofLp x.val-P.center i)=‖x.val-p i‖^2 at G
            rw [mpActualAmbientRadius,G,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
          let b:=e i
          have bz:z∈b.target:=by
            change P.mpActualOriginalExteriorRadius i z<B.width i
            rw [dx]
            exact I.trans ((wW i).trans_le (by simpa only [zero_add] using L₀ i))
          let y:=b.symm z
          have Y:y∈b.source:=b.map_target bz
          have jy : collarIncl e i y=j x:=(collarIncl_agrees e i y Y).trans (congrArg f (b.right_inv bz))
          have r : y.2.1.val=P.mpActualOriginalExteriorRadius i z:=
            (P.mp_actual_signed_exterior_transition_reads_same_inverse_physical_point i 1 (B.width i)
              (B.width_pos i) B.polarAnchor (B.positiveSep P i) z bz).2.1
          have yR : y.2.1.val≤0+w i:=by rw [r,dx,zero_add]; exact I.le
          have zK := Kall i y (jy.symm ▸ M) yR
          exact Or.inr (mem_iUnion.mpr ⟨i,jy ▸ zK⟩)
    · cases m with
      | inl m=>exact (X (mem_range_self m)).elim
      | inr m =>
        rcases m with ⟨i,x,xneg⟩
        have r : x.2.1.val≤0:=not_lt.mp xneg
        have y : collarIncl e i x=Sum.inr ⟨i,⟨x,xneg⟩⟩:=collarIncl_beyond e i x xneg
        have XZ : collarIncl e i x∈Z:=y.symm ▸ M
        have XW : x.2.1.val≤0+w i:=by rw [zero_add]; exact r.trans (w0 i).le
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,y ▸ Kall i x XZ XW⟩))
  · intro m M
    rcases M with (⟨x,X,rfl⟩|M)|⟨x,X,rfl⟩
    · exact subset_closure (mem_range_self x)
    · obtain ⟨i,M⟩:=mem_iUnion.mp M
      exact KZ i M
    · exact subset_closure (mem_range_self x)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.exact_true_closure_compact_part_and_one_same_cut_end
