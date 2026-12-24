import C30RSeatEndsTheOrdinaryAndWhollyReachedOriginalCountingPacketsRetainAOneToOneMaterialSourceOnOnePositivePhysicalWidthOfTheirOwnMarkedSectionR3
import C30RSeatEndsTransportedMaterialImmersion
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The zero-time local inverses of the chosen physical normal exponential
give rank and smoothness at every entered material clock on the same strip.
In particular this holds at the actual height D.h; no estimate of this
height and no injectivity of the recutting angular map is used. -/
theorem one_registered_pure_material_reference_is_a_smooth_full_rank_spacetime_map_at_its_own_real_section_height_and_every_other_clock_at_the_same_positive_radius
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(up:Bool)
 (D:PhysicalReferenceForOneOriginalMark R c)(paid:OriginalSameNativeOrdinarySourcePacket R c up D):
 let C:=↥c.val;let E:=ℝ×(ℝ×C)
 ∃(ch:ChartedSpace (ℝ×ℝ) C)(J:E→M)(a:ℝ),
   letI :ChartedSpace (ℝ×ℝ) C:=ch
   let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let I4:=RModel.prod A
   IsManifold I ∞ C ∧ 0<a ∧ a≤D.use ∧
   (∀(z:↥(Ioo (0:ℝ) D.a)×C),∃hx:J (z.1.val,0,z.2)∈H.outside,
      D.b z=H.actualOrbitProjection ⟨J (z.1.val,0,z.2),hx⟩) ∧
   (∀(z:↥(Ioo (0:ℝ) D.a)×C),(D.g z).val=J (z.1.val,D.h (z.1.val,z.2),z.2)) ∧
   (∀r∈Ioo (0:ℝ) a,∀s (w:ℝ×C),J (r,w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J (r,w))) ∧
   ∀r∈Ioo (0:ℝ) a,∀t y,
     J (r,t,y)∈H.outside ∧ ContMDiffAt I4 STModel ∞ J (r,t,y) ∧ Injective (mfderiv I4 STModel J (r,t,y)):=by
 classical
 intro C E
 obtain ⟨ch,u,V,N,ε,ep,da,man,ps,us,vs,bound,rb,rg,doc,act,room,heights,angle,sign,inj,forward⟩:=paid
 letI :ChartedSpace (ℝ×ℝ) C:=ch
 let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let I4:=RModel.prod A
 letI :IsManifold I ∞ C:=man
 let Q:=if up then H else H.horizonTimeReverse
 let J:E→M:=fun w=>Q.actualExpBase (V w.2,w.1 • N w.2)
 obtain ⟨d,dp,axis⟩:=room
 let a:=min d D.use
 have ap:0<a:=lt_min dp D.positive
 have ad:a≤d:=min_le_left _ _
 have au:a≤D.use:=min_le_right _ _
 have aε:a≤ε:=au.trans (D.bound.trans da)
 let Ω:Set E:={w|w.1∈Ioo 0 a};let Z:Set E:={w|w∈Ω ∧ w.2.1=0}
 let shift:=fun (s:ℝ)(z:E)=>(z.1,z.2.1+s,D.P.eval s z.2.2)
 let Φ:=fun (s:ℝ)=>H.flow.eval (orientedStationaryTime up s)
 have ss(s:ℝ):ContMDiff I4 I4 ∞ (shift s):=by
   have tt:ContMDiff I4 RModel ∞ (fun w:E=>w.2.1+s):=(contMDiff_fst.comp contMDiff_snd).add contMDiff_const
   have yy:ContMDiff I4 I ∞ (fun w:E=>D.P.eval s w.2.2):=ps.comp (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_snd))
   exact contMDiff_fst.prodMk (tt.prodMk yy)
 have sinv(s:ℝ):LeftInverse (shift (-s)) (shift s):=by
   rintro ⟨r,t,y⟩
   change (r,(t+s)+(-s),D.P.eval (-s) (D.P.eval s y))=(r,t,y)
   rw [←D.P.add,neg_add_cancel,D.P.zero];simp
 have inv(s:ℝ):LeftInverse (Φ (-s)) (Φ s):=by
   intro p
   have sg:orientedStationaryTime up (-s)= -orientedStationaryTime up s:=by cases up <;> simp [orientedStationaryTime]
   change H.flow.eval (orientedStationaryTime up (-s)) (H.flow.eval (orientedStationaryTime up s) p)=p
   rw [sg,←H.flow.add,neg_add_cancel,H.flow.zero]
 have dom(z:E)(hz:z∈Ω):z.1∈Ioo (0:ℝ) ε:=⟨hz.1,hz.2.trans_le aε⟩
 have maps(s:ℝ):MapsTo (shift s) Ω Ω:=fun _ hz=>hz
 have cov(s:ℝ)(z:E)(hz:z∈Ω):J (shift s z)=Φ s (J z):=act z.1 (dom z hz) s z.2
 have hull(w:E)(hw:w∈Ω):∃s z,z∈Z ∧ shift s z=w:=by
   rcases w with ⟨r,t,y⟩
   refine ⟨t,(r,0,D.P.eval (-t) y),⟨hw,rfl⟩,?_⟩
   change (r,0+t,D.P.eval t (D.P.eval (-t) y))=(r,t,y)
   rw [zero_add,←D.P.add,add_neg_cancel,D.P.zero]
 have smooth:=every_attained_translate_of_the_zero_section_inherits_the_smoothness_and_injective_derivative_of_the_same_material_map_from_equivariance_on_the_open_reached_sheet Ω Z (isOpen_Ioo.preimage continuous_fst) shift Φ J ss (fun s=>H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)) sinv inv maps cov hull
 have seed(z:E)(hz:z∈Z):ContMDiffAt I4 STModel ∞ J z ∧ Injective (mfderiv I4 STModel J z):=by
   rcases z with ⟨r,t,y⟩
   have zero:t=0:=hz.2
   subst t
   have rpos:0<r:=hz.1.1
   have rd:r<d:=hz.1.2.trans_le ad
   obtain ⟨B,atB,old,both⟩:=axis r ⟨(neg_lt_zero.mpr dp).trans rpos,rd⟩ y
   let z:E:=(r,0,y)
   obtain ⟨fs,bs⟩:=both z atB
   have eq:B.symm ∘ J=ᶠ[𝓝 z] id:=by
     filter_upwards [B.open_source.mem_nhds atB] with w hw
     change B.symm (J w)=w
     rw [show J w=B w from old hw,B.left_inv hw]
   have calc':mfderiv I4 I4 (B.symm ∘ J) z=mfderiv I4 I4 id z:=eq.mfderiv_eq
   rw [mfderiv_comp z (bs.mdifferentiableAt (by simp)) (fs.mdifferentiableAt (by simp)),mfderiv_id] at calc'
   refine ⟨fs,?_⟩
   intro v w same
   have undo(u:TangentSpace I4 z):mfderiv STModel I4 B.symm (J z) (mfderiv I4 STModel J z u)=u:=congrArg (fun L=>L u) calc'
   exact (undo v).symm.trans ((congrArg (mfderiv STModel I4 B.symm (J z)) same).trans (undo w))
 refine ⟨ch,J,a,man,ap,au,rb,rg,?_,?_⟩
 · intro r rr s w
   exact act r ⟨rr.1,rr.2.trans_le aε⟩ s w
 · intro r rr t y
   exact ⟨doc r ⟨rr.1,rr.2.trans_le aε⟩ (t,y),smooth seed (r,t,y) rr⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_registered_pure_material_reference_is_a_smooth_full_rank_spacetime_map_at_its_own_real_section_height_and_every_other_clock_at_the_same_positive_radius
