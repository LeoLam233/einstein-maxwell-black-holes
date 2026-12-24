import C30RSeatEndsEachTruePhysicalStationaryReferenceBranchContributesItsOwnPositiveAngularAreaToTheSameSignedSectionTestOnEveryActualMaterialRoomR5
import C30RSeatEndsActualFibreNumber
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option autoImplicit false

/-- Local-to-global input demanded by the original degree calculation,
with no implicit claim that the recut W is one-to-one. The open sheets
are disjoint for the *true zero-time reference*. The injected map G is
instead the actual physical old-section embedding on its truncated
material collar. This distinction permits all critical points of W.

The single-chart identity on the one active reference sheet is applied
to a characteristic function; no regular values, orientation choices
or setwise integral identities for the other sheets are input. -/
theorem the_true_old_section_parameterization_and_disjoint_reference_inverse_charts_turn_one_weighted_material_test_into_the_full_measurable_source_piece_of_the_actual_fibre_count
    {X Y J:Type*}[MeasurableSpace X][MeasurableSpace Y][Fintype J]
    (μ:Measure X)(ν:Measure Y)(G:Y→X)(gm:Measurable G)(W:Y→Y)
    (S:Set X)(Γ E:Set Y)(A:J→Set Y)(j:J)(u v:Y→ℝ)(F:X→ℝ)(g:J→Y→ℝ)
    (sm:MeasurableSet S)(jm:MeasurableSet Γ)(active:MapsTo W Γ (A j))
    (disj:Pairwise fun j k=>Disjoint (A j) (A k))
    (off:∀k y,y∉A k→g k y=0)(slab:∀k y,g k (W y)≠0→y∈E)
    (embedded:InjOn G E)(inSlab:Γ⊆E)(onto:S⊆G '' Γ)
    (localTest:∀Z:Set X,MeasurableSet Z→Z⊆S→
        let ψ:=Z.indicator (fun _:X=>(1:ℝ))
        (∫z in S,ψ z*F z ∂μ)=∫s in Γ,ψ (G s)*((u s-v s)*g j (W s)) ∂ν):
    ∀Z:Set X,MeasurableSet Z→Z⊆S→
      (∫z in Z,F z ∂μ)=∫s in G ⁻¹' Z,(u s-v s)*(∑'k:J,g k (W s)) ∂ν:=by
  classical
  intro Z zm zs
  let ψ:=Z.indicator (fun _:X=>(1:ℝ))
  let k:=fun s:Y=>(u s-v s)*g j (W s)
  have xp(z:X):ψ z*F z=Z.indicator F z:=by by_cases h:z∈Z <;> simp [ψ,h]
  have all(s:Y)(hs:s∈Γ):(∑'i:J,g i (W s))=g j (W s):=by
    rw [tsum_fintype]
    apply Finset.sum_eq_single j
    · intro i _ ij
      exact off i _ (fun h=>(Set.disjoint_left.mp (disj ij)) h (active hs))
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have yz(s:Y)(hs:s∉Γ)(z:G s∈Z):(∑'i:J,g i (W s))=0:=by
    have h0(i:J):g i (W s)=0:=by
      by_contra ne
      obtain ⟨p,pΓ,eq⟩:=onto (zs z)
      exact hs ((embedded (inSlab pΓ) (slab i s ne) eq) ▸ pΓ)
    simp [h0]
  let U:=G ⁻¹' Z
  have um:MeasurableSet U:=gm zm
  have left:(∫z in S,ψ z*F z ∂μ)=∫z in Z,F z ∂μ:=by
    rw [show (fun z=>ψ z*F z)=Z.indicator F from funext xp,integral_indicator zm,
      Measure.restrict_restrict zm,inter_eq_self_of_subset_left zs]
  have yprice(s:Y):Γ.indicator (fun t=>ψ (G t)*k t) s=U.indicator (fun t=>(u t-v t)*(∑'i:J,g i (W t))) s:=by
    by_cases hg:s∈U
    · have gx:G s∈Z:=hg
      by_cases hs:s∈Γ
      · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hg,all s hs]
        have w1:ψ (G s)=1:=Set.indicator_of_mem gx _
        simp only [w1,one_mul,k]
      · rw [Set.indicator_of_notMem hs,Set.indicator_of_mem hg,yz s hs gx,mul_zero]
    · have gx:G s∉Z:=hg
      by_cases hs:s∈Γ <;> simp [hg,gx,hs,ψ]
  calc
    _=∫z in S,ψ z*F z ∂μ:=left.symm
    _=∫s in Γ,ψ (G s)*k s ∂ν:=localTest Z zm zs
    _=∫s,Γ.indicator (fun t=>ψ (G t)*k t) s ∂ν:=(integral_indicator jm).symm
    _=∫s,U.indicator (fun t=>(u t-v t)*(∑'i:J,g i (W t))) s ∂ν:=integral_congr_ae (Eventually.of_forall yprice)
    _=_:=integral_indicator um

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_old_section_parameterization_and_disjoint_reference_inverse_charts_turn_one_weighted_material_test_into_the_full_measurable_source_piece_of_the_actual_fibre_count
