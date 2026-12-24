import C30RSeatEndsSmoothRadialInverse
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- All *the same* affine radii are smooth functions of the real stationary
time and the moving projective label, including the actual zero-time section.
The positivity is with respect to the true affine ordering on each attained
ray. No additional angular chart or return period is chosen. -/
theorem one_attained_sheet_clock_supplies_its_own_joint_smooth_affine_radius_and_smooth_moving_zero_section
    {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]
    {X:Type*}[TopologicalSpace X][ChartedSpace A X][IsManifold 𝓘(ℝ,A) ∞ X]
    (Ω:Set (ℝ×X))(U:ℝ×X→ℝ)(P:ℝ→X→X)(G:ℝ→(ℝ×X)→(ℝ×X))
    (u:∀w∈Ω,ContMDiffAt (RModel.prod 𝓘(ℝ,A)) RModel ∞ U w)
    (regular:∀x r,(r,x)∈Ω→∃v>0,HasDerivAt (fun a:ℝ=>U (a,x)) v r)
    (E:Ω≃ₜ(ℝ×X))(graph:∀w:Ω,E w=(U w.val,w.val.2))
    (label:∀t x,(E.symm (t,x)).val.2=x):
    let R:=fun w:ℝ×X=>(E.symm w).val.1
    ContMDiff (RModel.prod 𝓘(ℝ,A)) RModel ∞ R ∧
      ContMDiff 𝓘(ℝ,A) RModel ∞ (fun x:X=>R (0,x)) ∧
      (∀t x,(R (t,x),x)∈Ω ∧ U (R (t,x),x)=t) ∧
      (∀w∈Ω,R (U w,w.2)=w.1) ∧
      (∀s w,w∈Ω→G s w∈Ω→(G s w).2=P s w.2→U (G s w)=U w+s→
          R (U w+s,P s w.2)=(G s w).1):=by
  intro R
  have same(t:ℝ)(x:X):(E.symm (t,x)).val=(R (t,x),x):=Prod.ext rfl (label t x)
  have base(t:ℝ)(x:X):(R (t,x),x)∈Ω ∧ U (R (t,x),x)=t:=by
    have atW:U (E.symm (t,x)).val=t:=congrArg Prod.fst ((graph (E.symm (t,x))).symm.trans (E.apply_symm_apply (t,x)))
    exact ⟨same t x ▸ (E.symm (t,x)).property,same t x ▸ atW⟩
  have back(w:ℝ×X)(hw:w∈Ω):R (U w,w.2)=w.1:=by
    change (E.symm (U w,w.2)).val.1=w.1
    rw [←graph ⟨w,hw⟩,E.symm_apply_apply]
  have rc:Continuous R:=continuous_fst.comp (continuous_subtype_val.comp E.symm.continuous)
  have sc:=smooth_stationary_time_with_a_positive_true_ray_derivative_makes_its_existing_full_fibre_homeomorphism_a_jointly_smooth_inverse U R rc (fun t x=>(base t x).2)
    (fun t x=>u _ (base t x).1) (fun t x=>regular x _ (base t x).1)
  refine ⟨sc,sc.comp (contMDiff_const.prodMk contMDiff_id),base,back,?_⟩
  intro s w _ h label' equiv
  simpa only [label',equiv] using back (G s w) h
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_attained_sheet_clock_supplies_its_own_joint_smooth_affine_radius_and_smooth_moving_zero_section
