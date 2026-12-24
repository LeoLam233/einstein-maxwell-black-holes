
import TOD2_REALIZATION_ACTUAL_CUT_COMPACT_SIGNED_CLOSED_RADIAL_PATCH_R2
import TOD2_REALIZATION_KN_ACTUAL_CUT_AMBIENT_CLOSURE_TRUE_INGRESS_GRAPH_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CUT_SMOOTH_IMMERSED_CARTESIAN_GRAPH_R6

/-! One compact original truncated hypersurface and one marked
Euclidean tail cover the literal ambient closure of the KN cut,
with the actual inner sphere kept in its signed collar. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace Metric ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2240000

theorem kn_actual_original_cut_closed_core_and_same_shifted_cartesian_tail
    (P:Parameters) (lo hi ρ τ R:ℝ) (hl:lo<outer P) (hh:outer P<hi)
    (hρ:0<ρ) (hhi:hi≤outer P+ρ) :
    let e:=knOriginalOnlyIngoingTransitions P lo hi hl hh
    let S:=knActualShiftedCartesianOpen P
    let j:=exteriorIncl e∘knActualOriginalCutGraph P ρ τ hρ
    (∃K:Set (Space e),IsCompact K∧closure (range j)=K∪j '' {x:S|R<‖x.val‖}) ∧
    (frontier (range (exteriorIncl e))).Nonempty := by
  intro e S j
  let X:=KNExteriorCarrier P
  let V:=KNSignedCollarCarrier lo hi
  let f:=exteriorIncl e
  let h:=original_exterior_openEmbedding e
  let q:=knActualOriginalCutGraph P ρ τ hρ
  let Z:=closure (range j)
  let U:Set X:={x|knActualOriginalExteriorCutClock P ρ hρ x=τ}
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : CompactSpace KNUnitDirection:=original_actual_unit_sphere_is_compact
  have Jc:Continuous j:=h.continuous.comp (kn_actual_native_cut_same_cartesian_graph_has_smooth_tangent P ρ τ hρ).1.continuous
  have J : range j=f '' U:=by
    rw [show j=f∘q from rfl,range_comp,(kn_actual_native_cut_is_one_exact_shifted_cartesian_graph P ρ τ hρ).2]
  have Q : f ⁻¹' Z=U:=by
    change f ⁻¹' closure (range j)=U
    rw [J]
    exact h.isOpenMap.preimage_closure_image h.injective h.continuous U
      (isClosed_eq (kn_actual_original_exterior_cut_clock_smooth P ρ hρ).continuous continuous_const)
  have In : Z∩range f=range j:=by rw [←image_preimage_eq_inter_range,Q,J]
  let b:=outer P
  let d:=hi-b
  let w:=d/2
  have d₀:0<d:=sub_pos.mpr hh
  have w₀:0<w:=half_pos d₀
  have wd:w<d:=half_lt_self d₀
  have bd:b+d≤hi:=by unfold d; linarith
  choose c A using kn_actual_original_cut_ambient_closure_is_same_closed_ingress_graph P lo hi ρ τ hl hh hρ hhi
  have a (x:V) (_:x.2.1.val<b+d) :
      collarIncl e () x∈Z↔b≤x.2.1.val∧x.1=(τ+c)+1*(x.2.1.val-b) := by
    change collarIncl e () x∈closure (range j)↔_
    rw [J]
    simpa only [one_mul] using A x
  obtain ⟨K,Kc,KZ,Kall⟩:=original_actual_cut_closed_radial_patch_compact_in_its_same_signed_collar
    (S:=KNUnitDirection) lo hi b d w (τ+c) 1 hl bd wd (collarIncl e ()) (original_collar_openEmbedding e ()).continuous Z a
  let N:Set S:={x|b+w-P.M≤‖x.val‖∧‖x.val‖≤R}
  have Nc:IsCompact N:=by
    let B:Set SpaceModel:={x|b+w-P.M≤‖x‖∧‖x‖≤R}
    have cB:IsClosed B:=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have sB:B⊆closedBall (0:SpaceModel) R:=fun x X=>by simpa only [mem_closedBall,dist_zero_right] using X.2
    have nB:(Subtype.val:S→SpaceModel) '' N=B:=by
      ext x
      constructor
      · rintro ⟨y,Y,rfl⟩
        exact Y
      · intro L
        have v: b-P.M<‖x‖:=by linarith only [w₀,L.1]
        exact ⟨⟨x,v⟩,L,rfl⟩
    exact IsEmbedding.subtypeVal.isCompact_iff.mpr (nB.symm ▸ (isCompact_closedBall _ _).of_isClosed_subset cB sB)
  have rx (x:S):(q x).2.1.val=‖x.val‖+P.M:=rfl
  constructor
  · refine ⟨j '' N∪K,(Nc.image Jc).union Kc,Subset.antisymm ?_ ?_⟩
    · intro m L
      by_cases hm:m∈range f
      · obtain ⟨x,rfl⟩:m∈range j:=by rw [←In]; exact ⟨L,hm⟩
        by_cases xr:R<‖x.val‖
        · exact Or.inr ⟨x,xr,rfl⟩
        · by_cases M:b+w-P.M≤‖x.val‖
          · exact Or.inl (Or.inl ⟨x,⟨M,le_of_not_gt xr⟩,rfl⟩)
          · let t:=q x
            have r:t.2.1.val<b+w:=by rw [rx]; linarith only [lt_of_not_ge M]
            have tx:t∈(e ()).target:=r.trans (by unfold w d; linarith only [d₀])
            let y:V:=(e ()).symm t
            have Y:y∈(e ()).source:=(e ()).map_target tx
            have dy:y.2.1.val=t.2.1.val:=by
              change (knExteriorToSignedCollar P 1 lo hi hl hh t).2.1.val=t.2.1.val
              simp only [knExteriorToSignedCollar,dite_eq_left (show t.2.1.val<hi from tx)]
            have E : collarIncl e () y=j x:=(collarIncl_agrees e () y Y).trans
              (congrArg f ((e ()).right_inv tx))
            have L₁ := Kall y (E.symm ▸ L) (dy.symm ▸ r.le)
            exact Or.inl (Or.inr (E ▸ L₁))
      · cases m with
        | inl x=>exact (hm (mem_range_self x)).elim
        | inr v =>
          rcases v with ⟨i,y,Y⟩
          cases i
          have E:=collarIncl_beyond e () y Y
          have r:y.2.1.val≤b:=not_lt.mp Y
          exact Or.inl (Or.inr (E ▸ Kall y (E.symm ▸ L) (r.trans (le_add_of_nonneg_right w₀.le))))
    · rintro m ((⟨x,_,rfl⟩|Y)|⟨x,_,rfl⟩)
      · exact subset_closure (mem_range_self x)
      · exact KZ Y
      · exact subset_closure (mem_range_self x)
  · let n : KNUnitDirection:=⟨![0,0,1],by norm_num [spatialDot,Fin.sum_univ_three]⟩
    let y:V:=((τ+c),⟨b,hl,hh⟩,n)
    let z:=collarIncl e () y
    have Z₁:z∈Z:=by
      change collarIncl e () y∈closure (range j)
      rw [J]
      exact (A y).mpr ⟨le_rfl,by change τ+c=τ+c+(b-b); ring⟩
    have sub:range j⊆range f:=by rintro _ ⟨x,rfl⟩; exact ⟨q x,rfl⟩
    have Z₂:z∈closure (range f):=closure_mono sub (show z∈closure (range j) from Z₁)
    have z₀:z∉range f:=by
      have Y : y∉(e ()).source:=by
        change ¬outer P<b
        exact lt_irrefl b
      rw [show z=Sum.inr ⟨(),⟨y,Y⟩⟩ from collarIncl_beyond e () y Y]
      rintro ⟨x,H⟩
      cases H
    exact ⟨z,Z₂,fun D=>z₀ (interior_subset D)⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_cut_closed_core_and_same_shifted_cartesian_tail
