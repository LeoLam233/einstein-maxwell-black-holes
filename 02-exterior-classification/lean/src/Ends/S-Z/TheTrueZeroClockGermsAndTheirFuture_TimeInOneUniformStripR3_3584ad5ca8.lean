import CAUSAL_ACTUAL_COVER_STATIONARY_ORDER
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
theorem actual_transport_of_two_pointwise_smooth_inverse_germs_uses_only_their_original_local_agreement_not_uniform_regularity_on_a_chosen_box
 (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:StationaryFlow C)
 (ps:ContMDiff (RModel.prod 𝓘(ℝ,Θ)) 𝓘(ℝ,Θ) ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
 (J:ℝ×(ℝ×C)→M)(b:ℝ)(cov:∀r∈Ioo (0:ℝ) b,∀s (w:ℝ×C),J (r,w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J (r,w)))
 (r:ℝ)(hr:r∈Ioo 0 b)(t:ℝ)(y:C):
 let I:=𝓘(ℝ,Θ);let I4:=RModel.prod (RModel.prod I)
 (∀a:C,∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,(r,(0:ℝ),a)∈B.source ∧ J=ᶠ[𝓝 (r,(0:ℝ),a)] B ∧
    ContMDiffAt I4 STModel ∞ J (r,0,a) ∧ ContMDiffAt STModel I4 ∞ B.symm (J (r,0,a))) →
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
 have near:J=ᶠ[𝓝 (Sx z)] B:=cz.symm ▸ old
 have regularAt:ContMDiffAt I4 STModel ∞ J (Sx z) ∧ ContMDiffAt STModel I4 ∞ B.symm (J (Sx z)):=cz.symm ▸ regular
 let F:=Sx.toOpenPartialHomeomorph.trans (B.trans Fy.toOpenPartialHomeomorph)
 have zo:z∈F.source:=⟨trivial,ub,trivial⟩
 have inB:∀ᶠ u:E in 𝓝 z,Sx u∈B.source:=Sx.continuous.continuousAt.tendsto.eventually (B.open_source.mem_nhds ub)
 have rr:∀ᶠ u:E in 𝓝 z,u.1∈Ioo (0:ℝ) b:=continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hr)
 have identity: J=ᶠ[𝓝 z] F:=by
   filter_upwards [Sx.continuous.continuousAt.tendsto.eventually near,rr] with u hB gr
   have eq:J (sh t (Sx u))=Fy (J (Sx u)):=cov u.1 gr t (Sx u).2
   have recover:sh t (Sx u)=u:=Sx.left_inv u
   change J u=Fy (B (Sx u))
   rw [←hB,←eq,recover]
 have j0:J z=F z:=identity.self_of_nhds
 have bs:ContMDiffAt I4 STModel ∞ B (Sx z):=regularAt.1.congr_of_eventuallyEq near.symm
 have fs:ContMDiffAt I4 STModel ∞ F z:=(φs s _).comp z (bs.comp z ((ss (-t)) z))
 have js:=fs.congr_of_eventuallyEq identity
 have cancel:Fy.symm (F z)=B (Sx z):=Fy.left_inv _
 have ins:ContMDiffAt STModel I4 ∞ B.symm (Fy.symm (F z)):=by
   rw [cancel,←near.self_of_nhds];exact regularAt.2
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

/-- The same four-dimensional inverse and physical future clock need only be
checked on positive radii close to the zero section and at time zero, on the
actual given compact angle. All real log times are then consequences, not
assumptions on a noncompact interval. -/
theorem the_open_zero_time_material_germs_and_their_true_future_clock_give_one_common_strip_of_smooth_physical_inverses_and_the_real_future_velocity_at_all_stationary_times
 (H:ClassificationInput (M:=M) (S:=S))[CompactSpace C](P:StationaryFlow C)
 (ps:ContMDiff (RModel.prod 𝓘(ℝ,Θ)) 𝓘(ℝ,Θ) ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (J:ℝ×(ℝ×C)→M)(a:ℝ)(ap:0<a)
 (act:∀u∈Ioo (0:ℝ) a,∀s (w:ℝ×C),J (u,w.1+s,P.eval s w.2)=H.flow.eval s (J (u,w)))
 (zero:∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→
  let L:=RModel.prod (RModel.prod 𝓘(ℝ,Θ));let w:=(z.1,(0:ℝ),z.2);let c:=fun t:ℝ=>J (z.1,t,z.2)
  (∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈B.source ∧ J=ᶠ[𝓝 w] B ∧ ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ B.symm (J w)) ∧
  FutureCausal H.g H.timeDirection (c 0) (velocity c 0)):
 ∃d>0,d≤a ∧ ∀u∈Ioo (0:ℝ) d,∀(t:ℝ)(y:C),
  let L:=RModel.prod (RModel.prod 𝓘(ℝ,Θ));let w:=(u,t,y);let c:=fun s:ℝ=>J (u,s,y)
  (∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈B.source ∧ J=ᶠ[𝓝 w] B ∧ ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ B.symm (J w)) ∧
   FutureCausal H.g H.timeDirection (c t) (velocity c t):=by
 classical
 let L:=RModel.prod (RModel.prod 𝓘(ℝ,Θ))
 let good:Set (ℝ×C):={z|0<z.1→
  let w:=(z.1,(0:ℝ),z.2);let c:=fun t:ℝ=>J (z.1,t,z.2)
  (∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,w∈B.source ∧ J=ᶠ[𝓝 w] B ∧ ContMDiffAt L STModel ∞ J w ∧ ContMDiffAt STModel L ∞ B.symm (J w)) ∧
  FutureCausal H.g H.timeDirection (c 0) (velocity c 0)}
 have base:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior good:=by
   rintro ⟨u,y⟩ ⟨(rfl:u=0),_⟩;exact mem_interior_iff_mem_nhds.mpr (zero y)
 obtain ⟨O,Z,oo,_,src,all,box⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior base
 obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp (oo.mem_nhds (src (mem_singleton (0:ℝ))))
 let d:=min ε a
 refine ⟨d,lt_min ep ap,min_le_right _ _,?_⟩
 intro u hu t y
 have ua:u∈Ioo (0:ℝ) a:=⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
 have uε:u<ε:=hu.2.trans_le (min_le_left _ _)
 have ub:u∈O:=ball (show u∈Metric.ball (0:ℝ) ε by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1] using uε)
 have g(v:C):(u,v)∈good:=interior_subset (box ⟨ub,all (mem_univ v)⟩)
 have signed(r:ℝ)(hr:r∈Ioo (0:ℝ) a)(s:ℝ)(w:ℝ×C):J (r,w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime true s) (J (r,w)):=act r hr s w
 obtain ⟨B,hB,qB,js,isB,_⟩:=actual_transport_of_two_pointwise_smooth_inverse_germs_uses_only_their_original_local_agreement_not_uniform_regularity_on_a_chosen_box H true P ps J a signed u ua t y (fun v=>((g v) hu.1).1)
 refine ⟨⟨B,hB,qB,js,isB⟩,?_⟩
 let v:=P.eval (-t) y
 let c:=fun s:ℝ=>J (u,s,v)
 let φ:=H.flow.eval t
 let f:=fun s:ℝ=>s-t
 have f0:f t=0:=sub_self t
 have baseC:=((g v) hu.1)
 have c0:MDifferentiableAt RModel STModel c 0:=by
   have line:ContMDiffAt RModel L ∞ (fun s:ℝ=>(u,s,v)) 0:=contMDiffAt_const.prodMk (contMDiffAt_id.prodMk contMDiffAt_const)
   exact (baseC.1.choose_spec.2.2.1.comp (0:ℝ) line).mdifferentiableAt (by simp)
 have cd:MDifferentiableAt RModel STModel c (f t):=f0.symm ▸ c0
 have future:FutureCausal H.g H.timeDirection (c (f t)) (velocity c (f t)):=f0.symm ▸ baseC.2
 have df:HasDerivAt f 1 t:=by simpa only [f] using (hasDerivAt_id' t).sub_const t
 have dm:MDifferentiableAt RModel RModel f t:=mdifferentiableAt_iff_differentiableAt.mpr df.differentiableAt
 have d1:mfderiv RModel RModel f t (1:ℝ)=1:=by rw [mfderiv_eq_fderiv,df.hasFDerivAt.fderiv];change (1:ℝ) • (1:ℝ) = 1;exact one_smul ℝ (1:ℝ)
 have v1:velocity (c∘f) t=velocity c (f t):=by
   unfold velocity
   exact (mfderiv_comp_apply t cd dm (1 : TangentSpace RModel t)).trans (congrArg (fun x : TangentSpace RModel (f t)=>mfderiv RModel STModel c (f t) x) d1)
 have φs:ContMDiff STModel STModel ∞ φ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
 have v2:velocity (φ ∘ (c∘f)) t=mfderiv STModel STModel φ (c (f t)) (velocity (c∘f) t):=by
   unfold velocity
   exact mfderiv_comp_apply t (φs.contMDiffAt.mdifferentiableAt (by simp)) (cd.comp t dm) 1
 have carry: (fun s:ℝ=>J (u,s,y))=φ ∘ (c∘f):=by
   funext s
   have hit:=act u ua t (s-t,v)
   simpa only [φ,c,f,Function.comp_apply,sub_add_cancel,v,←P.add,add_neg_cancel,P.zero] using hit
 rw [carry,v2,v1]
 exact H.stationary_futureCausal t (c (f t)) (velocity c (f t)) future
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_open_zero_time_material_germs_and_their_true_future_clock_give_one_common_strip_of_smooth_physical_inverses_and_the_real_future_velocity_at_all_stationary_times
