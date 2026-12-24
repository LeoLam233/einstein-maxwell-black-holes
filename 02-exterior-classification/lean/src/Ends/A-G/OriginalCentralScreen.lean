import C30RSeatEndsZeroMaterialTangentRank
import RAY_ACTUAL_FLIGHT_PHYSICAL_JET_R2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- At the true marked origin, obtain the entire three-by-three physical
Gram from the actual radial geodesic and the actual label map. This also
keeps its exact (unscaled) native radius derivative in physical tangents. -/
theorem the_true_radial_and_section_derivatives_split_the_entire_central_material_metric_into_its_original_rank_two_screen
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    {X:Type*}[TopologicalSpace X][ChartedSpace V X][IsManifold 𝓘(ℝ,V) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(L:X→M×SpaceTimeModel)(x:X):
    let I:=𝓘(ℝ,V);let K:=RModel.prod I;let w:=((0:ℝ),x)
    let q:=fun y:X=>(L y).1;let k:TVec (q x):=(L x).2
    let J:=fun z:ℝ×X=>(H.originalCenteredAffinePhase (L z.2) z.1).1
    let T:=mfderiv K STModel J w;let D:=mfderiv I STModel q x
    ContMDiffAt K STModel ∞ J w→H.g (q x) k k=0→(∀v:TangentSpace I x,H.g (q x) k (D v)=0)→
    (∀v:TangentSpace K w,T v=v.1 • k + D v.2) ∧
    ∀v u:TangentSpace K w,H.g (J w) (T v) (T u)=H.g (q x) (D v.2) (D u.2):=by
  intro I K w q k J T D js nk no
  let kk:SpaceTimeModel:=k
  let A:(ℝ×V)→L[ℝ]SpaceTimeModel:=T
  let B:V→L[ℝ]SpaceTimeModel:=D
  change (∀v:ℝ×V,A v=v.1 • kk + B v.2) ∧ ∀v u:ℝ×V,H.g (J w) (A v) (A u)=H.g (q x) (B v.2) (B u.2)
  have ad:=js.mdifferentiableAt (by decide)
  let rr:ℝ→ℝ×X:=fun t=>(t,x);let yy:X→ℝ×X:=fun y=>(0,y)
  have dr:MDifferentiableAt RModel K rr 0:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have dy:MDifferentiableAt I K yy x:=mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have dr1:mfderiv RModel K rr 0 (1:ℝ)=(1,0):=by
    change mfderiv RModel K (fun t:ℝ=>(id t,(fun _:ℝ=>x) t)) 0 (1:ℝ)=_
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const]
    change ((1:ℝ),0)=_;rfl
  have dyv(v:TangentSpace I x):mfderiv I K yy x v=(0,v):=by
    change mfderiv I K (fun y:X=>((fun _:X=>(0:ℝ)) y,id y)) x v=_
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_id,mfderiv_const]
    change (0,v)=_;rfl
  have dom:=(true_zero_read H (L x)).1
  have init:=(true_zero_read H (L x)).2
  have jet:=((H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L x)).2.2.2.2 0 dom).physical_jet
  have vel:mfderiv RModel STModel (J∘rr) 0 (1:ℝ)=k:=jet.2.trans (congrArg Prod.snd init)
  have rc:=mfderiv_comp_apply 0 ad dr (1:ℝ)
  have kcol:A (1,0)=kk:=by
    change mfderiv RModel STModel (J∘rr) 0 (1:ℝ)=A (mfderiv RModel K rr 0 (1:ℝ)) at rc
    rw [dr1] at rc
    exact rc.symm.trans vel
  have eq:J∘yy=q:=funext (fun y=>congrArg Prod.fst (true_zero_read H (L y)).2)
  have theta(v:V):A (0,v)=B v:=by
    have rc:=mfderiv_comp_apply x ad dy v
    change mfderiv I STModel (J∘yy) x v=A (mfderiv I K yy x v) at rc
    have bv:mfderiv I STModel (J∘yy) x v=B v:=by rw [eq];rfl
    exact (congrArg A (dyv v)).symm.trans (rc.symm.trans bv)
  have split(v:ℝ×V):A v=v.1 • kk + B v.2:=by
    have parts:v=v.1 • ((1,0):ℝ×V)+(0,v.2):=by ext <;> simp
    calc A v=A (v.1 • ((1,0):ℝ×V)+(0,v.2)):=congrArg A parts
         _=_:=by rw [A.map_add,A.map_smul,kcol,theta]
  refine ⟨split,?_⟩
  intro v u
  have center:J w=q x:=congrArg Prod.fst init
  rw [center,split,split]
  let g:ChartBilinear:=H.g (q x)
  have nn(z:V):g (B z) kk=0:=(actualMetric_symmetry H.g H.lorentz (q x) (B z) k).trans (no z)
  have no'(z:V):g kk (B z)=0:=no z
  have nk':g kk kk=0:=nk
  change g (v.1 • kk+B v.2) (u.1 • kk+B u.2)=g (B v.2) (B u.2)
  simp only [map_add,add_apply,map_smul,smul_apply,nk',no',nn,smul_zero,zero_add,add_zero]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_radial_and_section_derivatives_split_the_entire_central_material_metric_into_its_original_rank_two_screen
