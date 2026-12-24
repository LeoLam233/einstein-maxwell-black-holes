import C30RSeatEndsTheSameActualOrdinaryZeroTimeReferenceAndItsOwnRecalledGraphHeightKeepTheOriginalFiniteConormalOnOneUniformPositiveStripOfTheWholePhysicalAngularComponentR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Θ" => (ℝ×ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Θ C][IsManifold 𝓘(ℝ,Θ) ∞ C]

/-- Transport the genuine four-dimensional chart, not just its derivative.
Both directions are read from the actual signed time action.  The old
graph height may be arbitrarily large; the radius alone is restricted. -/
theorem the_actual_signed_stationary_orbit_of_each_zero_time_material_room_gives_the_same_exponential_an_open_smooth_spacetime_inverse_at_every_entered_clock
 (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:StationaryFlow C)
 (ps:ContMDiff (RModel.prod 𝓘(ℝ,Θ)) 𝓘(ℝ,Θ) ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
 (J:ℝ×(ℝ×C)→M)(b:ℝ)(cov:∀r∈Ioo (0:ℝ) b,∀s (w:ℝ×C),J (r,w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J (r,w)))
 (r:ℝ)(hr:r∈Ioo 0 b)(t:ℝ)(y:C):
 let I:=𝓘(ℝ,Θ);let I4:=RModel.prod (RModel.prod I)
 (∀a:C,∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,(r,(0:ℝ),a)∈B.source ∧ EqOn J B B.source ∧
    (∀u∈B.source,ContMDiffAt I4 STModel ∞ J u ∧ ContMDiffAt STModel I4 ∞ B.symm (J u))) →
 let z:=(r,t,y)
 ∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,z∈B.source ∧ J=ᶠ[𝓝 z] B ∧ ContMDiffAt I4 STModel ∞ J z ∧ ContMDiffAt STModel I4 ∞ B.symm (J z) ∧
       Injective (mfderiv I4 STModel J z):=by
 classical
 intro I I4 zero z
 let E:=ℝ×(ℝ×C)
 let sh:=fun (s:ℝ)(u:E)=>(u.1,u.2.1+s,P.eval s u.2.2)
 have ss(s:ℝ):ContMDiff I4 I4 ∞ (sh s):=by
   have tt:ContMDiff I4 RModel ∞ (fun w:E=>w.2.1+s):=(contMDiff_fst.comp contMDiff_snd).add contMDiff_const
   have aa:ContMDiff I4 I ∞ (fun w:E=>P.eval s w.2.2):=ps.comp (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_snd))
   exact contMDiff_fst.prodMk (tt.prodMk aa)
 have undo(s:ℝ)(u:E):sh (-s) (sh s u)=u:=by
   rcases u with ⟨r,t,y⟩
   change (r,(t+s)+(-s),P.eval (-s) (P.eval s y))=(r,t,y)
   rw [←P.add,neg_add_cancel,P.zero];simp
 let Sx : E ≃ₜ E :=
   { toFun := sh (-t)
     invFun := sh t
     left_inv := fun u => by simpa only [neg_neg] using undo (-t) u
     right_inv := undo t
     continuous_toFun := (ss _).continuous
     continuous_invFun := (ss _).continuous }
 let s:=orientedStationaryTime up t
 have φs(a:ℝ):ContMDiff STModel STModel ∞ (H.flow.eval a):=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have inv(a:ℝ)(x:M):H.flow.eval (-a) (H.flow.eval a x)=x:=by rw [←H.flow.add,neg_add_cancel,H.flow.zero]
 let Fy : M ≃ₜ M :=
   { toFun := H.flow.eval s
     invFun := H.flow.eval (-s)
     left_inv := inv s
     right_inv := fun x => by simpa only [neg_neg] using inv (-s) x
     continuous_toFun := (φs _).continuous
     continuous_invFun := (φs _).continuous }
 obtain ⟨B,bc,old,regular⟩:=zero (P.eval (-t) y)
 have cz:Sx z=(r,0,P.eval (-t) y):=by change (r,t+ -t,P.eval (-t) y)=(r,0,P.eval (-t) y);rw [add_neg_cancel]
 have ub:Sx z∈B.source:=cz.symm ▸ bc
 let F:=Sx.toOpenPartialHomeomorph.trans (B.trans Fy.toOpenPartialHomeomorph)
 have zo:z∈F.source:=⟨trivial,ub,trivial⟩
 have inB:∀ᶠ u:E in 𝓝 z,Sx u∈B.source:=Sx.continuous.continuousAt.tendsto.eventually (B.open_source.mem_nhds ub)
 have rr:∀ᶠ u:E in 𝓝 z,u.1∈Ioo (0:ℝ) b:=continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hr)
 have identity: J=ᶠ[𝓝 z] F:=by
   filter_upwards [inB,rr] with u hB gr
   have eq:J (sh t (Sx u))=Fy (J (Sx u)):=cov u.1 gr t (Sx u).2
   have recover:sh t (Sx u)=u:=Sx.left_inv u
   change J u=Fy (B (Sx u))
   rw [←old hB,←eq,recover]
 have j0:J z=F z:=identity.self_of_nhds
 have bs:ContMDiffAt I4 STModel ∞ B (Sx z):=(regular (Sx z) ub).1.congr_of_eventuallyEq ((B.open_source.eventually_mem ub).mono fun u hu=>(old hu).symm)
 have fs:ContMDiffAt I4 STModel ∞ F z:=(φs s _).comp z (bs.comp z ((ss (-t)) z))
 have js:=fs.congr_of_eventuallyEq identity
 have cancel:Fy.symm (F z)=B (Sx z):=Fy.left_inv _
 have ins:ContMDiffAt STModel I4 ∞ B.symm (Fy.symm (F z)):=by
   rw [cancel,←old ub];exact (regular _ ub).2
 have back:ContMDiffAt STModel I4 ∞ F.symm (F z):=(ss t _).comp _ (ins.comp _ ((φs (-s)) _))
 have rev:ContMDiffAt STModel I4 ∞ F.symm (J z):=j0.symm ▸ back
 have v:F.symm∘J=ᶠ[𝓝 z] id:=by
   filter_upwards [identity,F.open_source.eventually_mem zo] with u eq us
   change F.symm (J u)=u;rw [eq,F.left_inv us]
 have comp:=v.mfderiv_eq (I:=I4) (I':=I4)
 rw [mfderiv_comp z (rev.mdifferentiableAt (by simp)) (js.mdifferentiableAt (by simp)),mfderiv_id] at comp
 refine ⟨F,zo,identity,js,rev,?_⟩
 intro u w equal
 have left(a:TangentSpace I4 z):mfderiv STModel I4 F.symm (J z) (mfderiv I4 STModel J z a)=a:=congrArg (fun L=>L a) comp
 exact (left u).symm.trans ((congrArg (mfderiv STModel I4 F.symm (J z)) equal).trans (left w))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_signed_stationary_orbit_of_each_zero_time_material_room_gives_the_same_exponential_an_open_smooth_spacetime_inverse_at_every_entered_clock
