import C30RSeatEndsOriginalMixedClocks
import C30RSeatEndsPeriodModels
open Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
def ActualReturnRayModels (H:ClassificationInput (M:=M) (S:=S))(z:M×SpaceTimeModel)(b:ℝ×ℝ)(T:ℝ):Prop:=
    let I:=H.originalCenteredAffineDomain z;let f:=readLift b;let m:=b.2⁻¹
    (m=1→I=univ ∧ SurjOn (fun r:ℝ=>T*r/b.1) I univ ∧ ∀r:ℝ,T*(f r)/b.1=T*r/b.1+T) ∧
     (m≠1→let o:=b.1/(1-m);let κ:=Real.log m/T;let A:=fun r:ℝ=>if 1<m then r-o else o-r
       let C:=A ⁻¹' Ioi 0;let clock:=fun r:ℝ=>Real.log (A r)/κ
       f o=o ∧ κ≠0 ∧ Real.exp (κ*T)=m ∧ C⊆I ∧ SurjOn A C (Ioi 0) ∧ SurjOn clock C univ ∧
        (∀r:ℝ,A (f r)=m*A r) ∧ ∀r∈C,f r∈C ∧ clock (f r)=clock r+T)

/-- Real end preparation, not an abstract collar hypothesis. Produced from
the original R20 section and its actual missing angular subsets, with a clock
ON THE ENTIRE PHYSICALLY ATTAINED TRANSLATION LINE or the actual fixed-origin
half-line as appropriate at every angular return. The limiting event at the
affine fixed point is not inserted into the ambient spacetime. -/
theorem the_original_mixed_R20_inner_edge_produces_both_compact_missing_signs_and_the_full_physical_translation_or_dilation_models_at_each_of_their_real_angular_returns
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let D:=H.originalPhysicalSeparatedDoubleSurface
    ∃(F:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark E k ∧ Continuous (fun w:ℝ×E=>F w.1 w.2) ∧
      (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
      ∃(U:Set E)(orig:U→D)(K:Bool→Set E),IsOpen U ∧ IsOpenEmbedding orig ∧
       (∀x:U,∀o:D,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 o.val ↔ o=orig x) ∧
       (∀x:E,x.val.point∈H.HplusClosed∩H.HminusClosed→x∈U) ∧
       Uᶜ=K true∪K false ∧ Disjoint (K true) (K false) ∧
       ∀up:Bool,IsCompact (K up) ∧ (∀x∈K up,x.val.point∈(if up then H.Hplus else H.Hminus)) ∧
        (∀s x,x∈K up→F s x∈K up) ∧
        ∀x∈K up,∀T>0,F T x=x→
         let z:=(k x).2;let s:=orientedStationaryTime up T
         ∃b:ℝ×ℝ,0<b.1 ∧ 0<b.2 ∧
          ActualAffineRead H z (H.stationaryPhase s z) b ∧
          (∀u∈H.originalCenteredAffineDomain z,H.originalCenteredAffinePhase z (readLift b u)=phaseScale b.2 (H.stationaryPhase s (H.originalCenteredAffinePhase z u))) ∧
          ActualReturnRayModels H z b T :=by
  intro E D
  obtain ⟨F,k,mk,cont,idF,grp,U,orig,K,uo,emb,original,db,cover,disjoint,each⟩:=
    original_corner_angles_and_both_pure_missing_sets_of_the_same_R20_section_have_a_genuine_global_stationary_action_and_strict_advance_at_every_actual_first_return R
  refine ⟨F,k,mk,cont,idF,grp,U,orig,K,uo,emb,original,db,cover,disjoint,?_⟩
  intro up
  obtain ⟨compact,ordinary,P,pt,_,b,paid,_,returns⟩:=each up
  refine ⟨compact,ordinary,fun s x hx=>(pt s ⟨x,hx⟩) ▸ (P s ⟨x,hx⟩).property,?_⟩
  intro x hx T tp cycle z s
  let y:K up:=⟨x,hx⟩
  have py:P T y=y:=Subtype.ext ((pt T y).trans cycle)
  obtain ⟨drift,_,bij,phys,_⟩:=returns y T tp py
  have backward:F (-T) x=x:=by
    calc F (-T) x=F (-T) (F T x):=by rw [cycle]
         _=x:=by rw [←grp,neg_add_cancel,idF]
  have cut:P (-s) y=y:=by
    apply Subtype.ext
    rw [pt]
    change F (-orientedStationaryTime up T) x=x
    cases up <;> simp only [orientedStationaryTime,Bool.false_eq_true,ite_false,ite_true,neg_neg] <;> assumption
  have raw:ActualAffineRead H z (H.stationaryPhase s z) (b s y):=by
    have v:=(paid s y).1
    rw [cut] at v
    exact v
  exact ⟨b s y,drift,raw.2.1,raw,phys,
    a_genuine_advancing_return_on_an_original_maximal_affine_ray_produces_its_entire_translation_or_dilation_model_and_onto_physical_period_clock H z (b s y) raw.2.1 drift bij T tp⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_mixed_R20_inner_edge_produces_both_compact_missing_signs_and_the_full_physical_translation_or_dilation_models_at_each_of_their_real_angular_returns
