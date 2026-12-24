import C30RSeatEndsSmoothStationaryReference
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import C30RSeatEndsOriginalSheetProduct
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The quotient chart and its inverse derivatives are produced in the
actual orbit-space atlas of H, with the original stationary flow (including
a nontrivial moving angle).  No angular inverse of the recut is used. -/
theorem the_actual_smooth_affine_DOC_and_its_charted_physical_stationary_tube_give_the_true_zero_time_reference_smooth_local_inverse_and_all_its_real_branch_derivatives
    {X E HX:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace HX]
    [TopologicalSpace X][ChartedSpace HX X](I:ModelWithCorners ℝ E HX)
    (H:ClassificationInput (M:=M) (S:=S))
    (J:ℝ×X→H.actualOutsideOpen)(P:StationaryFlow X)(e:ℝ≃ₜℝ)
    (ang:ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×X=>P.eval w.1 w.2))
    (physical:∀t x,(J (t,P.eval t x)).val=H.flow.eval (e t) (J (0,x)).val)
    (onZero:Continuous (fun x:X=>J (0,x)))
    (imm:∀x:X,∃G:OpenPartialHomeomorph (ℝ×X) H.actualOutsideOpen,(0,x)∈G.source ∧ EqOn G J G.source ∧
       ContMDiffAt (RModel.prod I) STModel ∞ G (0,x) ∧ ContMDiffAt STModel (RModel.prod I) ∞ G.symm (G (0,x))):
    letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let π:=H.actualOrbitProjection;let b:=fun x:X=>π (J (0,x))
    ∀x:X,∃B:OpenPartialHomeomorph X (OrbitSpace H.flow H.outside),x∈B.source ∧
      b x∈B.target ∧ (∀u,B u=b u) ∧ ContMDiffAt I CutModel ∞ b x ∧
      ContMDiffAt CutModel I ∞ B.symm (b x) ∧
      (∀v,mfderiv CutModel I B.symm (b x) (mfderiv I CutModel b x v)=v) ∧
      ∀v,mfderiv I CutModel b x (mfderiv CutModel I B.symm (b x) v)=v:=by
  letI :ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro π b x
  let D:=H.actualOutsideOpen;let Q:=OrbitSpace H.flow H.outside
  obtain ⟨τ,sm,E,se,si,read,transport⟩:=H.actualSmoothAffineProduct
  let eqv:D≃ₜℝ×Q:={E with continuous_toFun:=se.continuous,continuous_invFun:=si.continuous}
  let Ht:ℝ×X≃ₜℝ×X:=
    { toFun:=fun w=>(w.1,P.eval w.1 w.2)
      invFun:=fun w=>(w.1,P.eval (-w.1) w.2)
      left_inv:=by rintro ⟨t,u⟩;exact Prod.ext rfl (by change P.eval (-t) (P.eval t u)=u;rw [←P.add,neg_add_cancel,P.zero])
      right_inv:=by rintro ⟨t,u⟩;exact Prod.ext rfl (by change P.eval t (P.eval (-t) u)=u;rw [←P.add,add_neg_cancel,P.zero])
      continuous_toFun:=continuous_fst.prodMk ang.continuous
      continuous_invFun:=continuous_fst.prodMk (ang.continuous.comp (continuous_fst.neg.prodMk continuous_snd)) }
  have tran(t:ℝ)(p p':D)(v:p'.val=H.flow.eval t p.val):E p'=(t+τ p,π p):=by
    have old:(E.symm (τ p,π p)).val=p.val:=by rw [←read p,E.symm_apply_apply]
    have id:p'=E.symm (t+τ p,π p):=by
      apply Subtype.ext
      rw [v,transport,←old,transport,H.flow.add]
    rw [id,E.apply_symm_apply]
  obtain ⟨G,gx,g,forw,back⟩:=imm x
  let A:=Ht.toOpenPartialHomeomorph.trans (G.trans eqv.toOpenPartialHomeomorph)
  have z:Ht (0,x)=(0,x):=Prod.ext rfl (P.zero x)
  have ax:((0:ℝ),x)∈A.source:=by refine ⟨trivial,?_,trivial⟩;change Ht (0,x)∈G.source;rw [z];exact gx
  have coord(w:ℝ×X)(hw:w∈A.source):A w=(e w.1+τ (J (0,w.2)),b w.2):=by
    have cross:Ht w∈G.source:=hw.2.1
    change E (G (Ht w))=_
    rw [g cross]
    exact tran (e w.1) (J (0,w.2)) (J (Ht w)) (physical w.1 w.2)

  have Ns:ContMDiff RModel RModel ∞ (fun s:ℝ=> -s):=contMDiff_iff_contDiff.mpr contDiff_id.neg
  have HS:ContMDiff (RModel.prod I) (RModel.prod I) ∞ Ht:=contMDiff_fst.prodMk ang
  have HI:ContMDiff (RModel.prod I) (RModel.prod I) ∞ Ht.symm:=
    contMDiff_fst.prodMk (ang.comp ((Ns.comp contMDiff_fst).prodMk contMDiff_snd))
  have F:ContMDiffAt (RModel.prod I) (RModel.prod CutModel) ∞ A (0,x):=by
    change ContMDiffAt _ _ _ (E ∘ G ∘ Ht) _
    exact (se _).comp _ (((z.symm ▸ forw):ContMDiffAt _ _ _ G (Ht (0,x))).comp _ (HS _))
  have v:A (0,x)=E (G (0,x)):=by change E (G (Ht (0,x)))=_;rw [z]
  have rs:ContMDiffAt (RModel.prod CutModel) (RModel.prod I) ∞ A.symm (A (0,x)):=by
    rw [v]
    change ContMDiffAt _ _ _ (Ht.symm ∘ G.symm ∘ E.symm) _
    have b':ContMDiffAt STModel (RModel.prod I) ∞ G.symm (E.symm (E (G (0,x)))):=by rw [E.symm_apply_apply];exact back
    exact (HI _).comp _ (b'.comp _ (si _))
  obtain ⟨B,bx,bt,all,_,bs,iv,lr,rl⟩:=
    a_true_smooth_stationary_spacetime_room_has_a_smooth_zero_time_reference_inverse_in_both_native_directions_with_its_actual_two_inverse_derivatives I CutModel A e (fun x:X=>τ (J (0,x))) b (sm.continuous.comp onZero) x 0 ax coord F rs
  exact ⟨B,bx,bt,all,(funext all) ▸ bs,iv,lr,rl⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_smooth_affine_DOC_and_its_charted_physical_stationary_tube_give_the_true_zero_time_reference_smooth_local_inverse_and_all_its_real_branch_derivatives
