import TOD2_REALIZATION_ACTUAL_BOUNDARY_CUT_CHARTED_SPACE_FROM_INTERIOR_AND_ROOT_PATCHES_R8
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_SMOOTH_EUCLIDEAN_GRAPH_R3
import TOD2_REALIZATION_MP_ACTUAL_CUT_AMBIENT_CLOSURE_TRUE_CLOSED_RADIAL_GRAPH_R3

/-! The literal original MP cut closure has a true half-space
atlas, one physical affine germ at every original centre. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1620000
variable {k:ℕ}

theorem OriginalMPFiniteCutData.actual_native_cut_closure_has_physical_halfspace_atlas
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (T:OriginalMPFiniteCutData P B) (τ:ℝ) :
    let e:=B.transitions P
    let cut:=exteriorIncl e '' {y:P.actualMPExteriorOpen|T.nativeClock P B y=τ}
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) (closure cut:Set (Space e))) := by
  intro e cut
  let S:=P.mpActualEuclideanCutOpen
  let f:=exteriorIncl e
  let D:=closure cut
  let U₀:Set P.actualMPExteriorOpen:={x|T.nativeClock P B x=τ}
  let A:=P.mpActualEuclideanCutSourceEquivalence
  let j₀:=T.nativeCutGraphOnSameSpatial P B τ∘A.symm
  let j:=f∘j₀
  obtain ⟨JE,JR,_⟩:=T.nativeCutGraph_is_embedding_and_exact_level P B τ
  have cU : IsClosed U₀:=isClosed_eq (T.nativeClock_smooth P B).continuous continuous_const
  have F:=original_exterior_openEmbedding e
  have Q : f ⁻¹' D=U₀ := by
    change f ⁻¹' closure (f '' U₀)=_
    exact F.isOpenMap.preimage_closure_image F.injective F.continuous U₀ cU
  have JR₀ : range j₀=U₀ := by
    unfold j₀
    rw [range_comp,A.symm.surjective.range_eq,image_univ]
    exact JR
  have jr : range j=D∩range f := by
    rw [show j=f∘j₀ from rfl,range_comp,JR₀,←Q,image_preimage_eq_inter_range]
  have Hd (x:S):j x∈D := (show j x∈D∩range f from jr ▸ mem_range_self x).1
  let J:=fun x:S=>(⟨j x,Hd x⟩:D)
  have JS : IsOpenEmbedding J :=
    original_actual_open_embedding_of_exact_relative_open_image j
      (F.isEmbedding.comp (JE.comp A.symm.isEmbedding))
      D Hd (range f) F.isOpen_range jr
  choose c C using (fun i:Fin k=>T.nativeAmbientClosure_is_same_closed_signed_graphed_cut P B i τ)
  let W:=T.cutWidth
  have cap (i:Fin k) : 0+W i≤B.width i:=by
    simp only [zero_add]
    have H : W i≤2*T.cutWidth i:=by change T.cutWidth i≤2*T.cutWidth i;linarith only [T.width_pos i]
    exact H.trans (T.support_inside i).le
  have lo (i:Fin k):-(B.width i)<0:=neg_neg_of_pos (B.width_pos i)
  let E:=collarIncl e
  have A₀ (i:Fin k) (x:MPActualSignedCollar (B.width i)) (H:x.2.1.val<0+W i) :
      E i x∈D↔0≤x.2.1.val∧x.1=c i+T.cutC i*(x.2.1.val-0) := by
    simpa only [sub_zero] using C i x (by simpa only [zero_add] using H)
  have R₀ (i:Fin k) := original_root_radial_graph_embedding_is_open_in_exact_relative_closure
    (S:=KNUnitDirection) (-(B.width i)) (B.width i) 0 (W i) (c i) (T.cutC i) (lo i) (cap i)
    (E i) (original_collar_openEmbedding e i) D (A₀ i)
  choose Rd Re using R₀
  let R:=fun (i:Fin k) (z:originalBoundedClosedRadialRoom (W i)×KNUnitDirection)=>
    (⟨E i (originalRootRadialGraph (-(B.width i)) (B.width i) 0 (W i) (c i) (T.cutC i) (lo i) (cap i) z),Rd i z⟩:D)
  apply original_cut_relative_interior_and_root_cover_has_halfspace_atlas S J JS W R Re
  intro x
  by_cases ex:x.val∈range f
  · left
    obtain ⟨s,h⟩ := (show x.val∈range j from jr.symm ▸ ⟨x.property,ex⟩)
    exact ⟨s,Subtype.ext h⟩
  · right
    rcases x with ⟨x,X₀⟩
    cases x with
    | inl y => exact (ex (mem_range_self y)).elim
    | inr p =>
      rcases p with ⟨i,y,Y⟩
      have v : y.2.1.val≤0:=not_lt.mp Y
      have yW : y.2.1.val<W i:=v.trans_lt (T.width_pos i)
      have HE:E i y∈D:=by
        change collarIncl e i y∈D
        rw [collarIncl_beyond e i y Y]
        exact X₀
      have u := (C i y yW).mp HE
      have z : y.2.1.val=0:=le_antisymm v u.1
      let q:originalBoundedClosedRadialRoom (W i)×KNUnitDirection:=
        (⟨⟨0,(show (0:ℝ)≤0 from le_rfl)⟩,T.width_pos i⟩,y.2.2)
      have yq : originalRootRadialGraph (-(B.width i)) (B.width i) 0 (W i) (c i) (T.cutC i)
          (lo i) (cap i) q=y := by
        apply Prod.ext
        · change c i+T.cutC i*0=y.1
          rw [z] at u
          exact u.2.symm
        · apply Prod.ext
          · apply Subtype.ext
            change (0:ℝ)+0=y.2.1.val
            simp only [z,add_zero]
          · rfl
      refine ⟨i,q,Subtype.ext ?_⟩
      change E i (originalRootRadialGraph (-(B.width i)) (B.width i) 0 (W i) (c i) (T.cutC i)
        (lo i) (cap i) q)=_
      rw [yq]
      exact collarIncl_beyond e i y Y

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.actual_native_cut_closure_has_physical_halfspace_atlas
