import C30RSeatEndsTheActualPositiveAngularPeriodOfAWhollyAttainedCountedReferencePaysItsOwnConstantNonzeroPhysicalNormalRateAndASmoothFiniteTimeGaugeAtEveryOriginalMarkR4
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Reciprocal rescaling of the two physical null legs does not change the
actual normal tangent vector once the logarithmic ratio is translated. -/
theorem the_actual_affine_phase_of_a_genuine_material_corner_is_exactly_invariant_under_reciprocal_change_of_observer_normalization
 {H:ClassificationInput (M:=M) (S:=S)}(m:H.originalPhysicalSeparatedDoubleSurface)(B:H.ActualDoubleAxisMark m.val)
 (h f u v:ℝ)(hp:0<h)(fp:0<f):
 u • B.gaugedOutgoing h + v • B.gaugedIncoming h =
 (u*(h/f)) • B.gaugedOutgoing f+(v*(h/f)⁻¹) • B.gaugedIncoming f:=by
 have pos:∀g:ℝ,B.gaugedOutgoing g=g • B.gaugedOutgoing 1:=by intro g;simp [ActualDoubleAxisMark.gaugedOutgoing]
 have neg:∀g:ℝ,B.gaugedIncoming g=g⁻¹ • B.gaugedIncoming 1:=by
   intro g
   let a:SpaceTimeModel:=(B.phase true).2
   let n:SpaceTimeModel:=(B.phase false).2
   let G:=H.g m.val.point
   have sc:G (g • a) n=g*G a n:=congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L n) (G.map_smul g a)
   change (2*G (g • a) n)⁻¹ • n=g⁻¹ • ((2*G ((1:ℝ) • a) n)⁻¹ • n)
   rw [sc,one_smul,smul_smul,show 2*(g*G a n)=g*(2*G a n) by ring,mul_inv_rev,mul_comm]
 rw [pos h,neg h,pos f,neg f,smul_smul,smul_smul,smul_smul,smul_smul]
 have pp:u*h=u*(h/f)*f:=by field_simp [fp.ne']
 have mm:v*h⁻¹=v*(h/f)⁻¹*f⁻¹:=by field_simp [hp.ne',fp.ne']
 rw [pp,mm]

/-- A single width works for all angles and *all* real normal logarithms
in the same normalized frame, including arbitrarily large boosts. The
true affine geodesics exist, their positive points lie in the original
DOC, and each real log-fibre is strictly chronologically ordered. -/
theorem the_entire_normal_log_line_over_every_mark_of_the_same_wholly_attained_physical_component_has_original_flights_and_is_strictly_ordered_in_its_one_true_exterior_wedge
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding φ)
 (kc:IsCompact (range φ))(kn:IsConnected (range φ))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (h w:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m):
 let X:=H.originalPhysicalSeparatedDoubleSurface
 let J:=fun (r l:ℝ)(m:X)=>originalCornerNormalPhase (fun z:X=>z.val.point)
   (fun z:X=>(B z).gaugedOutgoing (h z)) (fun z:X=>(B z).gaugedIncoming (h z)) m
   (r*Real.exp l*Real.exp (-w m)) (r*Real.exp (-l)*Real.exp (w m))
 ∃δ>0,∀r∈Ioo 0 δ,∀y:↥c.val,(∀l:ℝ,(∃v,H.Flight 1 (J r l (φ y)) v) ∧ H.actualExpBase (J r l (φ y))∈H.outside) ∧
 ∀s t:ℝ,s<t→Chronological H.g H.timeDirection (H.actualExpBase (J r s (φ y))) (H.actualExpBase (J r t (φ y))):=by
 classical
 intro X J
 obtain ⟨_,_,_,_,_,_,_,P,_,_,_,_,peq,_,_,_,_,act,_⟩:=reg
 let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
 have inv(s:ℝ)(m:X)(hm:m∈K):H.originalDoubleKillingLabel s m∈K:=by
   obtain ⟨y,rfl⟩:=hm;exact ⟨P.eval s y,act s y⟩
 obtain ⟨ch,man,f,o,fp,_,_,_,_,_,δ,dp,_,_,_,_,_,_,_,_,fl,ord⟩:=the_same_compact_material_body_supplies_its_original_reference_fibre_the_actual_marked_axes_and_the_full_strictly_ordered_normal_logarithm H x xR K kc kn inv B
 let phase:=originalCornerNormalPhase (fun z:X=>z.val.point) (fun z:X=>(B z).gaugedOutgoing (f z)) (fun z:X=>(B z).gaugedIncoming (f z))
 let R₀:=fun (r l:ℝ)(m:↥K)=>phase m.val (r*Real.exp (l+o m)) (r*Real.exp (-(l+o m)))
 let L:=fun m:↥K=>Real.log (h m.val/f m.val)-w m.val-o m
 have same(r s:ℝ)(m:↥K):J r s m.val=R₀ r (s+L m) m:=by
   have logratio:Real.exp (Real.log (h m.val/f m.val))=h m.val/f m.val:=Real.exp_log (div_pos (hp _) (fp _))
   have lr:s+L m+o m=s-w m.val+Real.log (h m.val/f m.val):=by unfold L;ring
   have lr': -(s+L m+o m)=(-s)+w m.val-Real.log (h m.val/f m.val):=by rw [lr];ring
   have left:(r*Real.exp s*Real.exp (-w m.val))*(h m.val/f m.val)=r*Real.exp (s+L m+o m):=by
     rw [lr,Real.exp_add,logratio,sub_eq_add_neg,Real.exp_add];ring
   have right:(r*Real.exp (-s)*Real.exp (w m.val))*(h m.val/f m.val)⁻¹=r*Real.exp (-(s+L m+o m)):=by
     rw [lr',Real.exp_sub,logratio,Real.exp_add,div_eq_mul_inv];ring
   change (m.val.val.point,_)=(m.val.val.point,_)
   congr 1
   exact (the_actual_affine_phase_of_a_genuine_material_corner_is_exactly_invariant_under_reciprocal_change_of_observer_normalization m.val (B m.val) (h m.val) (f m.val) _ _ (hp _) (fp _)).trans (by rw [left,right])
 refine ⟨δ,dp,?_⟩;intro r hr y
 let m:↥K:=⟨φ y,mem_range_self y⟩
 change (∀l:ℝ,(∃v,H.Flight 1 (J r l m.val) v) ∧ H.actualExpBase (J r l m.val)∈H.outside) ∧
   ∀s t:ℝ,s<t→Chronological H.g H.timeDirection (H.actualExpBase (J r s m.val)) (H.actualExpBase (J r t m.val))
 refine ⟨?_,?_⟩
 · intro l;rw [same]
   exact ⟨(fl r hr (l+L m) m).1,(fl r hr (l+L m) m).2.1⟩
 · intro s t st;rw [same,same];exact ord r hr (s+L m) (t+L m) (by linarith only [st]) m
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_entire_normal_log_line_over_every_mark_of_the_same_wholly_attained_physical_component_has_original_flights_and_is_strictly_ordered_in_its_one_true_exterior_wedge
