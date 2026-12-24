import C30RSeatEndsMissingSigns
import C30RSeatEndsFirstAdvance
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Produced from the original R20 edge: the actual material corner region, and
on BOTH compact missing signs its physical stationary affine action and
first-iterate advance. No corner, boost, periodicity or completed leaf at
a missing point is assumed. Only conclusions about a returning orbit are
conditioned on the return itself. -/
theorem original_corner_angles_and_both_pure_missing_sets_of_the_same_R20_section_have_a_genuine_global_stationary_action_and_strict_advance_at_every_actual_first_return
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let D:=H.originalPhysicalSeparatedDoubleSurface
    ∃(F:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark E k ∧ Continuous (fun w:ℝ×E=>F w.1 w.2) ∧
      (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
      ∃(U:Set E)(orig:U→D)(K:Bool→Set E),IsOpen U ∧ IsOpenEmbedding orig ∧
       (∀x:U,∀o:D,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val↔o=orig x) ∧
       (∀x:E,x.val.point∈H.HplusClosed∩H.HminusClosed→x∈U) ∧
       Uᶜ=K true∪K false ∧ Disjoint (K true) (K false) ∧
       ∀up:Bool,IsCompact (K up) ∧ (∀x∈K up,x.val.point∈(if up then H.Hplus else H.Hminus)) ∧
        ∃P:ℝ→K up→K up,(∀s x,(P s x).val=F s x.val) ∧ Continuous (fun w:ℝ×K up=>P w.1 w.2) ∧
         let z:=fun x:K up=>(k x.val).2
         ∃b:ℝ→K up→ℝ×ℝ,(∀s y,let w:=H.stationaryPhase s (z (P (-s) y));ActualAffineRead H (z y) w (b s y) ∧
             ∀e,ActualAffineRead H (z y) w e→e=b s y) ∧
          (∃A>0,∀s t:ℝ,A≤(if up then t-s else s-t)→∀y,(b s y).1<(b t y).1) ∧
          ∀(x:K up)(T:ℝ),0<T→P T x=x→
            let s:=orientedStationaryTime up T
            0<(b s x).1 ∧ StrictMono (readLift (b s x)) ∧
            BijOn (readLift (b s x)) (H.originalCenteredAffineDomain (z x)) (H.originalCenteredAffineDomain (z x)) ∧
            (∀r∈H.originalCenteredAffineDomain (z x),H.originalCenteredAffinePhase (z x) (readLift (b s x) r)=phaseScale (b s x).2 (H.stationaryPhase s (H.originalCenteredAffinePhase (z x) r))) ∧
            ∀n:ℕ,(b ((n:ℝ)*s) x).1=(readLift (b s x))^[n] 0 :=by
  intro E D
  obtain ⟨F,ct,idF,g,atlas⟩:=the_whole_R20_edge_has_a_true_equivariant_open_bifurcation_atlas_and_only_ordinary_angles_in_its_compact_complement R
  obtain ⟨k,mk,_⟩:=the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet R
  obtain ⟨routes,U,orig,uo,_,bc,bi,bo,db,iv,read,_,_⟩:=atlas k mk
  obtain ⟨K,cover,sep,each⟩:=the_true_closed_complement_of_an_original_open_bifurcation_atlas_splits_into_two_compact_invariant_ordinary_signs R F ct idF U uo db iv
  refine ⟨F,k,mk,ct,idF,g,U,orig,K,uo,IsOpenEmbedding.of_continuous_injective_isOpenMap bc bi bo,read,db,cover,sep,?_⟩
  intro up
  obtain ⟨compact,invar,ord⟩:=each up
  let P:=fun (s:ℝ)(x:K up)=>(⟨F s x.val,invar s x.val x.property⟩:K up)
  let z:=fun x:K up=>(k x.val).2
  obtain ⟨b,_,pc,idP,group,paid,base,A,apos,advance⟩:=the_actual_global_mixed_action_on_any_compact_invariant_ordinary_sign_set_has_its_unique_physical_affine_reads_and_uniform_strict_advance R F ct idF g k mk (fun s x=>routes s x) (K up) compact (fun s x=>invar s x.val x.property) up ord
  exact ⟨compact,ord,P,fun _ _=>rfl,pc,b,paid,⟨A,apos,advance⟩,
     even_the_first_angular_return_strictly_advances_the_true_affine_generator_on_a_compact_invariant_ordinary_set H up z P b idP group paid base A apos advance⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_corner_angles_and_both_pure_missing_sets_of_the_same_R20_section_have_a_genuine_global_stationary_action_and_strict_advance_at_every_actual_first_return
