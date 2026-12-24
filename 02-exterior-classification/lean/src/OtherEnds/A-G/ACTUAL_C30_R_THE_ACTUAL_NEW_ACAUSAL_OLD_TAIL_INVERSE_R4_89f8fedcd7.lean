import DOC_ACTUAL_OPEN_TAIL_TUBE_R2
import CAUSAL_ACTUAL_COVER_STATIONARY_ORDER
import TOD4_TOD5_S1_ACTUAL_REAL_OLD_AND_NEW_PHYSICAL_CLOCKS_GLUE_ONE_ACAUSAL_RELATIVELY_CLOSED_INTERFACE_IN_THE_ORIGINAL_DOC
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4

/-- The actual §4 cut S₁ may turn away from the old cut in its working band.
Its far inverse for the stationary projection is verifiably still precisely
the original marked tail, and *every* possible further representative over that
open orbit patch is precluded by acausality. Evaluating its own §4 clock inCut
the genuine stationary vector fixes the positive sign of the branch in §5. -/
theorem ClassificationInput.every_whole_selected_remote_patch_of_the_new_unchanged_acausal_cut_has_just_one_original_stationary_projection_branch_with_its_actual_positive_side_clock
    (H:ClassificationInput (M:=M) (S:=S)) (C P F:Set H.outside)(T:ℝ)(deep:H.R<T)
    (tail:(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι T ⊆ C)
    (ach:∀u v:H.outside,u∈C→v∈C→CausalIn H.g H.timeDirection H.outside u v→u=v)
    (clocks:∀u∈C,ActualS1LocalPhysicalSideClock H P F u):
    let π:=fun u:C=>H.actualOrbitProjection u.val
    let D:Set H.FarLabel:={x|T<‖x.val‖}
    let V:=H.actualTailQuotient '' D
    IsOpen V ∧ V.Nonempty ∧ IsOpen (π ⁻¹' V) ∧
    (∀x∈D,∀w:C,π w=H.actualTailQuotient x→w.val=(H.actualTailCut x).val) ∧
    ∃J:(π ⁻¹' V)≃ₜV,(∀w,(J w).val=π w.val) ∧
      (∀x∈D,∀q:V,q.val=H.actualTailQuotient x→(J.symm q).val.val=(H.actualTailCut x).val) ∧
      ∀w:π ⁻¹'V,FutureTimelike H.g H.timeDirection w.val.val.val (H.T w.val.val.val) ∧
        ∃(N:Set M)(d:M→ℝ),IsOpen N ∧ w.val.val.val∈N ∧ d w.val.val.val=0 ∧
          ContMDiffOn STModel RModel 1 d N ∧
          (∀y:H.outside,y.val∈N→(d y.val<0↔y∈P)∧(0<d y.val↔y∈F)) ∧
          (0:ℝ)<(mfderiv STModel RModel d w.val.val.val (H.T w.val.val.val):ℝ):=by
  classical
  intro π D V
  let b:=fun x:H.FarLabel=>(H.actualTailCut x).val
  have base(x:H.FarLabel):(b x).val=H.selectedEnd.ι x.val:=H.actualTailCut_val x
  have inCut(x:H.FarLabel)(xd:x∈D):b x∈C:=tail ⟨x.val,xd,(base x).symm⟩
  have unique(x:H.FarLabel)(xd:x∈D)(w:C)(eq:π w=H.actualTailQuotient x):w.val=b x:=by
    obtain ⟨s,hs⟩:=Quotient.exact eq.symm
    change H.flow.eval s (b x).val=w.val.val at hs
    let γ:=fun t:ℝ=>H.flow.eval t (b x).val
    have zero:γ 0=(b x).val:=H.flow.zero _
    have line:∀a t:ℝ,a<t→Chronological H.g H.timeDirection (γ a) (γ t):=by
      intro a t at'
      exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T H.complete_generator (b x).val
        (H.futureGeneratorOnOriginalTailOrbit (show (b x).val∈endTail H.selectedEnd.ι H.R from ⟨x.val,x.property,(base x).symm⟩)) at'
    rcases lt_trichotomy s 0 with sa|se|as'
    · have ch:=line s 0 sa
      change Chronological H.g H.timeDirection (H.flow.eval s (b x).val) (γ 0) at ch
      rw [hs,zero] at ch
      exact ach _ _ w.property (inCut x xd) (H.outside_causal_of_chronological ch)
    · apply Subtype.ext
      exact hs.symm.trans (by rw [se,H.flow.zero])
    · have ch:=line 0 s as'
      change Chronological H.g H.timeDirection (γ 0) (H.flow.eval s (b x).val) at ch
      rw [hs,zero] at ch
      exact (ach _ _ (inCut x xd) w.property (H.outside_causal_of_chronological ch)).symm
  have Dopen:IsOpen D:=isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have Vopen:IsOpen V:=H.actualTailQuotient_openEmbedding.isOpenMap _ Dopen
  have πc:Continuous π:=H.actualOutsideOrbitOpenProjection.continuous.comp continuous_subtype_val
  obtain ⟨v,vlarge⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel T
  let v₀:H.FarLabel:=⟨v,deep.trans vlarge⟩
  have vV:H.actualTailQuotient v₀∈V:=⟨v₀,vlarge,rfl⟩
  let All:Set (OrbitSpace H.flow H.outside):=range H.actualTailQuotient
  let E:H.FarLabel≃ₜAll:=H.actualTailQuotient_openEmbedding.isEmbedding.toHomeomorph
  have Vall:V⊆All:=by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩
  let read:V→H.FarLabel:=fun q=>E.symm ⟨q.val,Vall q.property⟩
  have rq(q:V):H.actualTailQuotient (read q)=q.val:=
    congrArg Subtype.val (E.apply_symm_apply ⟨q.val,Vall q.property⟩)
  have rc:Continuous read:=E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have deepRead(q:V):read q∈D:=by
    obtain ⟨x,xd,same⟩:=q.property
    have eqr:=H.actualTailQuotient_openEmbedding.injective ((rq q).trans same.symm)
    exact eqr.symm ▸ xd
  have bc:Continuous b:=by
    apply continuous_induced_rng.mpr
    have cb:Continuous (fun x:H.FarLabel=>H.selectedEnd.ι x.val):=H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val (fun x=>H.beyond_original_radius.trans x.property)
    change Continuous (fun x:H.FarLabel=>(b x).val)
    rw [funext base]
    exact cb
  let j:(π ⁻¹' V)→V:=fun w=>⟨π w.val,w.property⟩
  let k:V→(π ⁻¹' V):=fun q=>⟨⟨b (read q),inCut (read q) (deepRead q)⟩,by change H.actualTailQuotient (read q)∈V;rw [rq];exact q.property⟩
  have jC:Continuous j:=(πc.comp continuous_subtype_val).subtype_mk _
  have kC:Continuous k:=((bc.comp rc).subtype_mk _).subtype_mk _
  let J:(π ⁻¹'V)≃ₜV:=
    { toFun:=j
      invFun:=k
      left_inv:=fun w=>Subtype.ext (Subtype.ext (unique _ (deepRead (j w)) w.val (rq (j w)).symm).symm)
      right_inv:=fun q=>Subtype.ext (rq q)
      continuous_toFun:=jC
      continuous_invFun:=kC }
  refine ⟨Vopen,⟨_,vV⟩,Vopen.preimage πc,unique,J,fun _=>rfl,?_,?_⟩
  · intro x xd q same
    exact unique x xd (J.symm q).val ((rq q).trans same)
  · intro w
    obtain ⟨x,xd,arrive⟩:=w.property
    have eqp:w.val.val.val=H.selectedEnd.ι x.val:=
      (congrArg Subtype.val (unique x xd w.val arrive.symm)).trans (base x)
    have fut:FutureTimelike H.g H.timeDirection w.val.val.val (H.T w.val.val.val):=by
      rw [eqp]
      exact H.future_tail x.val x.property
    obtain ⟨O,d,Oo,Ow,d0,sm,sides,positive⟩:=clocks w.val.val w.val.property
    exact ⟨fut,O,d,Oo,Ow,d0,sm,sides,positive _ Ow _ ⟨fut.1.le,fut.2⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_whole_selected_remote_patch_of_the_new_unchanged_acausal_cut_has_just_one_original_stationary_projection_branch_with_its_actual_positive_side_clock
