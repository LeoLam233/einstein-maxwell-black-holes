import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
import TOD6_OTHER_END_ACTUAL_THE_INTRINSIC_MANIFOLD_HEIGHT_COLUMN_OF_THE_SECOND_EXPONENTIAL_AT_EVERY_DISPLACED_ZERO_HEIGHT_POINT_IS_ITS_OWN_REAL_TRANSVERSE_VECTOR_WITHOUT_ANY_WRITTEN_FRAME_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The two normal variables use the genuine same-point geodesic exponential;
the two remaining tangent columns are exactly the derivative of the marked
angular surface.  The statement does not replace its physical parametrization. -/
theorem the_one_intrinsic_first_jet_of_the_true_signed_physical_exponential_at_zero_is_its_two_unchanged_native_normal_legs_and_its_original_angular_tangent
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (H:ClassificationInput (M:=M) (S:=S))(q:C→M)(k n:C→SpaceTimeModel)(m:C):
 let I:=𝓘(ℝ,ℝ×ℝ);let L:=I.prod I
 let J:=fun z:(ℝ×ℝ)×C=>H.actualExpBase (q z.2,z.1.1 • k z.2+z.1.2 • n z.2)
 ContMDiffAt L STModel ∞ J (0,m) →
 J (0,m)=q m ∧ ∀u v:ℝ×ℝ,
 (show SpaceTimeModel from mfderiv L STModel J (0,m) (u,v))=
 u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv I STModel q m v):=by
 intro I L J js
 let A:((ℝ×ℝ)×(ℝ×ℝ))→L[ℝ]SpaceTimeModel:=mfderiv L STModel J (0,m)
 let B:(ℝ×ℝ)→L[ℝ]SpaceTimeModel:=mfderiv I STModel q m
 let rr:(ℝ×ℝ)→(ℝ×ℝ)×C:=fun t=>(t,m)
 let yy:C→(ℝ×ℝ)×C:=fun y=>(0,y)
 have dr:MDifferentiableAt I L rr 0:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
 have dy:MDifferentiableAt I L yy m:=mdifferentiableAt_const.prodMk mdifferentiableAt_id
 have dm(u:ℝ×ℝ):mfderiv I L rr 0 u=(u,0):=by
   change mfderiv I L (fun t:ℝ×ℝ=>(id t,(fun _:ℝ×ℝ=>m) t)) 0 u=_
   rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const]
   rfl
 have da(v:ℝ×ℝ):mfderiv I L yy m v=(0,v):=by
   change mfderiv I L (fun z:C=>((fun _:C=>(0:ℝ×ℝ)) z,id z)) m v=_
   rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_id,mfderiv_const]
   rfl
 have center(y:C):J (0,y)=q y:=by
   change H.actualExpBase (q y,(0:ℝ) • k y+(0:ℝ) • n y)=q y
   rw [zero_smul,zero_smul,add_zero]
   exact congrArg Prod.fst (H.actualExpPhase_zero_launch (q y))
 let X:=J∘rr
 let p:=q m
 let e:=extChartAt STModel p
 let D:(ℝ×ℝ)→L[ℝ]SpaceTimeModel:=(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (k m)+
     (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (n m)
 let W:(ℝ×ℝ)→L[ℝ]SpaceTimeModel:=(chartForward p p).comp D
 have hp:p∈e.source:=mem_extChartAt_source p
 have x0:X (0:ℝ×ℝ)=p:=center m
 have der:HasFDerivAt (e∘X) ((0:(ℝ×ℝ)→L[ℝ]SpaceTimeModel)+W) 0:=
   H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction
     (fun _:ℝ×ℝ=>p) (fun u=>D u) 0 p hp continuousAt_const D.map_zero 0 W (hasFDerivAt_const _ _) W.hasFDerivAt
 have ad:=js.mdifferentiableAt (by decide)
 have xd:MDifferentiableAt I STModel X 0:=ad.comp 0 dr
 have terminal:X (0:ℝ×ℝ)∈(chartAt SpaceTimeModel p).source:=by
   rw [x0];exact mem_chart_source _ p
 have he:MDifferentiableAt STModel STModel e (X (0:ℝ×ℝ)):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) terminal
 have radial(u:ℝ×ℝ):A (u,0)=D u:=by
   let Z:SpaceTimeModel:=mfderiv I STModel X 0 u
   have read:fderiv ℝ (e∘X) 0 u=chartForward p (X 0) Z:=by
     rw [←mfderiv_eq_fderiv,mfderiv_comp 0 he xd];rfl
   have res:chartForward p p Z=chartForward p p (D u):=by
     rw [der.fderiv,zero_add] at read
     exact ((congrArg (fun z:M=>chartForward p z Z) x0).symm.trans read.symm)
   have both:=congrArg (chartBackward p p) res
   have val:Z=D u:=(chartBackward_forward p p hp Z).symm.trans (both.trans (chartBackward_forward p p hp (D u)))
   have rc:=mfderiv_comp_apply 0 ad dr u
   change Z=A (mfderiv I L rr 0 u) at rc
   rw [dm] at rc
   exact rc.symm.trans val
 have chartEq:J∘yy=q:=funext center
 have angular(v:ℝ×ℝ):A (0,v)=B v:=by
   have rc:=mfderiv_comp_apply m ad dy v
   change mfderiv I STModel (J∘yy) m v=A (mfderiv I L yy m v) at rc
   have eq:mfderiv I STModel (J∘yy) m v=B v:=by rw [chartEq];rfl
   exact (congrArg A (da v)).symm.trans (rc.symm.trans eq)
 refine ⟨center m,?_⟩
 intro u v
 change A (u,v)=D u+B v
 have split:((u,v):(ℝ×ℝ)×(ℝ×ℝ))=(u,0)+(0,v):=by simp
 rw [split,A.map_add,radial,angular]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_intrinsic_first_jet_of_the_true_signed_physical_exponential_at_zero_is_its_two_unchanged_native_normal_legs_and_its_original_angular_tangent
