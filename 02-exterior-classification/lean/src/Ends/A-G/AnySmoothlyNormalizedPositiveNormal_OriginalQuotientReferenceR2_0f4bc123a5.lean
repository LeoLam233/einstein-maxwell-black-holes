import C30RSeatEndsTheWhollyAttainedPhysicalComponentProducesOneIdenticalMarkedReferenceAndItsEntireInjectiveOldSectionSourceBeforeAnyAngularPeriodOrSingleSheetAssumptionR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem outgoing_gauge_one {H:ClassificationInput (M:=M) (S:=S)}(m:H.originalPhysicalSeparatedDoubleSurface)
 (B:H.ActualDoubleAxisMark m.val)(f:ℝ):
 B.gaugedOutgoing f=f • B.gaugedOutgoing 1:=by simp [ActualDoubleAxisMark.gaugedOutgoing]
private theorem incoming_gauge_one {H:ClassificationInput (M:=M) (S:=S)}(m:H.originalPhysicalSeparatedDoubleSurface)
 (B:H.ActualDoubleAxisMark m.val)(f:ℝ):
 B.gaugedIncoming f=f⁻¹ • B.gaugedIncoming 1:=by
 let v:SpaceTimeModel:=(B.phase true).2
 let n:SpaceTimeModel:=(B.phase false).2
 let G:=H.g m.val.point
 have read:G (f • v) n=f*G v n:=(congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L n) (G.map_smul f v))
 change (2*G (f • v) n)⁻¹ • n=f⁻¹ • ((2*G ((1:ℝ) • v) n)⁻¹ • n)
 rw [read,one_smul,smul_smul,show 2*(f*G v n)=f*(2*G v n) by ring,mul_inv_rev,mul_comm]

/-- Rewriting the *actual* owned reference in any new balanced normalized
frame only changes the old zero by a single angular translation in log
radius ratio. The product radius, material mark, actual spacetime event,
and its quotient projection are all identical. No differentiability of
the old height or injectivity of a variable-time angular action is used. -/
theorem the_same_wholly_attained_counted_reference_is_the_actual_material_log_graph_in_any_reciprocally_rescaled_observer_frame_with_the_literal_original_event_and_projection
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (h w:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m):
 ∃l:↥c.val→ℝ,∀(r:↥(Ioo (0:ℝ) D.a))(y:↥c.val),
 let m:=φ y
 let p:=H.actualExpBase (m.val.point,
   (r.val*Real.exp (l y)*Real.exp (-w m)) • (B m).gaugedOutgoing (h m)+
   (r.val*Real.exp (-l y)*Real.exp (w m)) • (B m).gaugedIncoming (h m))
 ∃j:H.actualOutsideOpen,j.val=p ∧ D.b (r,y)=H.actualOrbitProjection j:=by
 classical
 obtain ⟨d,_,old,f,_,_,_,_,i,_,ad,_,_,_,oldpos,_,_,_,reads,quot,_⟩:=reg
 let l:=fun y:↥c.val=>Real.log (old (φ y)/h (φ y))+f y+w (φ y)
 refine ⟨l,?_⟩;intro r y m p
 let r':↥(Ioo (0:ℝ) d):=⟨r.val,ad ▸ r.property⟩
 refine ⟨i (r',y),?_,quot r r' rfl y⟩
 have e:Real.exp (l y)=old m/h m*Real.exp (f y)*Real.exp (w m):=by
   change Real.exp (Real.log (old m/h m)+f y+w m)=_
   rw [Real.exp_add,Real.exp_add,Real.exp_log (div_pos (oldpos m) (hp m))]
 have left:(r.val*Real.exp (l y)*Real.exp (-w m))*h m=(r.val*Real.exp (f y))*old m:=by
   rw [e,Real.exp_neg];field_simp [(hp m).ne'] <;> ring
 have right:(r.val*Real.exp (-l y)*Real.exp (w m))*(h m)⁻¹=(r.val*Real.exp (-f y))*(old m)⁻¹:=by
   rw [Real.exp_neg,e,Real.exp_neg];field_simp [(oldpos m).ne',(hp m).ne'] <;> ring
 have oldread: (i (r',y)).val=H.actualExpBase (m.val.point,
     (r.val*Real.exp (f y)) • (B m).gaugedOutgoing (old m)+(r.val*Real.exp (-f y)) • (B m).gaugedIncoming (old m)):=by
   simpa only [zero_add,originalCornerNormalPhase,r',m] using reads (r',y)
 rw [oldread]
 dsimp only [p]
 rw [outgoing_gauge_one m (B m) (h m),outgoing_gauge_one m (B m) (old m),
     incoming_gauge_one m (B m) (h m),incoming_gauge_one m (B m) (old m),
     smul_smul,smul_smul,smul_smul,smul_smul,left,right]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_wholly_attained_counted_reference_is_the_actual_material_log_graph_in_any_reciprocally_rescaled_observer_frame_with_the_literal_original_event_and_projection
