import C30RSeatEndsReferenceInverseFromSpacetime
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import C30RSeatEndsOriginalSheetProduct
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- The zero-time *physical* section of a genuine immersed material tube in the
original DOC is locally invertible onto the original stationary quotient. The
given inverse is only the four-dimensional spacetime inverse. Undoing the same
angular transport and using the actual smooth affine DOC splitting generates
the quotient inverse; the source S₁ time graph does not enter. -/
theorem quotienting_the_genuine_locally_invertible_material_spacetime_tube_by_its_original_stationary_flow_produces_all_true_zero_time_reference_inverses
    {X:Type*}[TopologicalSpace X](H:ClassificationInput (M:=M) (S:=S))
    (J:ℝ×X→H.actualOutsideOpen)(P:StationaryFlow X)(e:ℝ≃ₜℝ)
    (ang:Continuous (fun w:ℝ×X=>P.eval w.1 w.2))
    (physical:∀t x,(J (t,P.eval t x)).val=H.flow.eval (e t) (J (0,x)).val)
    (onZero:Continuous (fun x:X=>J (0,x)))
    (imm:∀x:X,∃G:OpenPartialHomeomorph (ℝ×X) H.actualOutsideOpen,(0,x)∈G.source ∧ EqOn G J G.source):
    let π:=H.actualOrbitProjection;let b:=fun x:X=>π (J (0,x))
    ∀x:X,∃B:OpenPartialHomeomorph X (OrbitSpace H.flow H.outside),x∈B.source ∧
      b x∈B.target ∧ ∀u,B u=b u:=by
  intro π b x
  let D:=H.actualOutsideOpen;let Q:=OrbitSpace H.flow H.outside
  letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  obtain ⟨τ,sm,E,se,si,read,transport⟩:=H.actualSmoothAffineProduct
  let eqv:D≃ₜℝ×Q:={E with continuous_toFun:=se.continuous,continuous_invFun:=si.continuous}
  let Ht:ℝ×X≃ₜℝ×X:=
    { toFun:=fun w=>(w.1,P.eval w.1 w.2)
      invFun:=fun w=>(w.1,P.eval (-w.1) w.2)
      left_inv:=by rintro ⟨t,u⟩;exact Prod.ext rfl (by change P.eval (-t) (P.eval t u)=u;rw [←P.add,neg_add_cancel,P.zero])
      right_inv:=by rintro ⟨t,u⟩;exact Prod.ext rfl (by change P.eval t (P.eval (-t) u)=u;rw [←P.add,add_neg_cancel,P.zero])
      continuous_toFun:=continuous_fst.prodMk ang
      continuous_invFun:=continuous_fst.prodMk (ang.comp (continuous_fst.neg.prodMk continuous_snd)) }
  have tran(t:ℝ)(p p':D)(v:p'.val=H.flow.eval t p.val):E p'=(t+τ p,π p):=by
    have old:(E.symm (τ p,π p)).val=p.val:=by rw [←read p,E.symm_apply_apply]
    have id:p'=E.symm (t+τ p,π p):=by
      apply Subtype.ext
      rw [v,transport,←old,transport,H.flow.add]
    rw [id,E.apply_symm_apply]
  obtain ⟨G,gx,g⟩:=imm x
  let A:=Ht.toOpenPartialHomeomorph.trans (G.trans eqv.toOpenPartialHomeomorph)
  have z:Ht (0,x)=(0,x):=Prod.ext rfl (P.zero x)
  have ax:((0:ℝ),x)∈A.source:=by refine ⟨trivial,?_,trivial⟩;change Ht (0,x)∈G.source;rw [z];exact gx
  have coord(w:ℝ×X)(hw:w∈A.source):A w=(e w.1+τ (J (0,w.2)),b w.2):=by
    have cross:Ht w∈G.source:=hw.2.1
    change E (G (Ht w))=_
    rw [g cross]
    exact tran (e w.1) (J (0,w.2)) (J (Ht w)) (physical w.1 w.2)
  obtain ⟨B,bx,bt,_,_,f,_,_⟩:=fixing_one_physical_quotient_clock_in_a_true_stationary_spacetime_tube_constructs_its_zero_time_reference_branch_and_its_actual_opposite_inverse A e (fun x:X=>τ (J (0,x))) b (sm.continuous.comp onZero) x 0 ax coord
  exact ⟨B,bx,bt,f⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.quotienting_the_genuine_locally_invertible_material_spacetime_tube_by_its_original_stationary_flow_produces_all_true_zero_time_reference_inverses
