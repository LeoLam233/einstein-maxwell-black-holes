import C30RSeatEndsTheSameOriginalGaussianExponentialOfTheLogarithmicallyReachedPhysicalHorizonHasItsOwnNonsingularSignedRoomAndTheExactConstantSurfaceGravityRowR3
import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
open Function Filter Set Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- This graph is in the old Gaussian clock t of the actual finite mark.
It does not posit a missing event on the bifurcation stratum and does not
bound the logarithmic height in the end reference coordinates. -/
theorem the_true_signed_gaussian_inverse_and_transverse_cut_covector_at_a_finite_material_axis_mark_give_the_same_original_sections_unique_smooth_height_over_actual_radius_and_angle
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ t:ℝ)(y:C)
    (price:ActualRegularLogGaussianPrice H V J κ t y)(axis:∀w,J 0 w=V w)
    (vs:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) STModel ∞ V)
    (ρ:M→ℝ)(rs:ContMDiffAt STModel RModel ∞ ρ (V (t,y)))(zero:ρ (V (t,y))=0)
    (read:∀ᶠ p:M in 𝓝 (V (t,y)),∀q:H.outside,q.val=p→(q∈G↔ρ p=0))
    (trans:mfderiv STModel RModel ρ (V (t,y)) (mfderiv (RModel.prod 𝓘(ℝ,Ω)) STModel V (t,y) (1,0))≠0):
    let E:=ℝ×Ω;let e:=chartAt Ω y;let x:E:=(0,e y)
    let K:=fun z:E×ℝ=>J z.1.1 (z.2,e.symm z.1.2)
    ∃b:E→ℝ,b x=t ∧ ContDiffAt ℝ ∞ b x ∧
      ∀ᶠ z:E×ℝ in 𝓝 (x,t),∀q:H.outside,q.val=K z→(q∈G↔z.2=b z.1):=by
  classical
  intro E e x K
  let j:=fun z:ℝ×(ℝ×Ω)=>J z.1 (z.2.1,e.symm z.2.2)
  let re:=fun z:E×ℝ=>(z.1.1,(z.2,z.1.2))
  have ey:e.symm (e y)=y:=e.left_inv (mem_chart_source _ _)
  have k0:K (x,t)=V (t,y):=by change J 0 (t,e.symm (e y))=V (t,y);rw [ey,axis]
  obtain ⟨⟨_,O,_,base,_,_,r⟩,_⟩:=price
  have jr:ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×Ω)) STModel ∞ j (0,(t,e y)):=(r _ base).2.1
  have wr:ContDiff ℝ ∞ re:=by change ContDiff ℝ ∞ (fun z:(ℝ×Ω)×ℝ=>(z.1.1,(z.2,z.1.2)));fun_prop
  have sm:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ K (x,t):=jr.comp (x,t) (contMDiffAt_iff_contDiffAt.mpr wr.contDiffAt)
  let F:=ρ ∘ K
  have atK:ContMDiffAt STModel RModel ∞ ρ (K (x,t)):=k0.symm ▸ rs
  have fs:ContDiffAt ℝ ∞ F (x,t):=contMDiffAt_iff_contDiffAt.mp (atK.comp (x,t) sm)
  let curve:=fun s:ℝ=>(x,s)
  let a:=fun s:ℝ=>(s,y)
  have gd:HasDerivAt curve ((0:E),1) t:=(hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have cd:MDifferentiableAt RModel 𝓘(ℝ,E×ℝ) curve t:=mdifferentiableAt_iff_differentiableAt.mpr gd.differentiableAt
  have cv:mfderiv RModel 𝓘(ℝ,E×ℝ) curve t (1:ℝ)=((0:E),1):=by rw [mfderiv_eq_fderiv];exact gd.deriv
  have ad:MDifferentiableAt RModel (RModel.prod 𝓘(ℝ,Ω)) a t:=mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have av:mfderiv RModel (RModel.prod 𝓘(ℝ,Ω)) a t (1:ℝ)=((1:ℝ),(0:Ω)):=by
    change mfderiv RModel (RModel.prod 𝓘(ℝ,Ω)) (fun s:ℝ=>(id s,(fun _:ℝ=>y) s)) t (1:ℝ)=_
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const];rfl
  have same:K ∘ curve=V ∘ a:=by funext s;change J 0 (s,e.symm (e y))=V (s,y);rw [ey,axis]
  have u:=mfderiv_comp_apply t (sm.mdifferentiableAt (by decide)) cd (1:ℝ)
  have v:=mfderiv_comp_apply t ((vs (t,y)).mdifferentiableAt (by decide)) ad (1:ℝ)
  rw [cv] at u
  rw [av] at v
  have col:mfderiv 𝓘(ℝ,E×ℝ) STModel K (x,t) (0,1)=mfderiv (RModel.prod 𝓘(ℝ,Ω)) STModel V (t,y) (1,0):=
    u.symm.trans ((congrArg (fun f:ℝ→M=>mfderiv RModel STModel f t (1:ℝ)) same).trans v)
  have nz:fderiv ℝ F (x,t) (0,1)≠0:=by
    have d:=mfderiv_comp_apply (x,t) (atK.mdifferentiableAt (by decide)) (sm.mdifferentiableAt (by decide)) ((0:E),1)
    change mfderiv 𝓘(ℝ,E×ℝ) RModel F (x,t) (0,1)=_ at d
    rw [mfderiv_eq_fderiv,col,k0] at d
    exact fun fail=>trans (d.symm.trans fail)
  have f0:F (x,t)=0:=by change ρ (K (x,t))=0;rwa [k0]
  obtain ⟨b,bx,bs,gr⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates {z|F z=0} x t F fs f0 nz (Eventually.of_forall (fun _=>Iff.rfl))
  refine ⟨b,bx,bs,?_⟩
  have pk:Tendsto K (𝓝 (x,t)) (𝓝 (V (t,y))):=k0 ▸ sm.continuousAt.tendsto
  filter_upwards [gr,pk.eventually read] with z hz hr
  exact fun q eq=>(hr q eq).trans hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_signed_gaussian_inverse_and_transverse_cut_covector_at_a_finite_material_axis_mark_give_the_same_original_sections_unique_smooth_height_over_actual_radius_and_angle
