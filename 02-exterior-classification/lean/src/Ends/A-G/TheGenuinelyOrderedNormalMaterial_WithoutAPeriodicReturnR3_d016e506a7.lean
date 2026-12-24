import C30RSeatEndsBeforeConstantSurfaceGravityTheRealAdvancingNormalBoostAlreadyGivesOneGlobalSmoothBalancedCutAndItsFullStationaryClockR3
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "Z₂" => (RModel.prod I₂)
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold I₂ ∞ C]

/-- Fix the receiving angle, not the emitting angle of the material boost.
The stationary argument is then an honest increasing smooth reparametrization
of its original real log-normal line. No periodic angular orbit is required. -/
theorem the_ordered_stationary_normal_reference_has_a_smooth_original_fixed_angle_time_reparametrization_with_strictly_positive_derivative_everywhere
 (P:ℝ→C→C)(zero:∀y,P 0 y=y)(group:∀t s y,P (t+s) y=P t (P s y))
 (smooth:ContMDiff Z₂ I₂ ∞ (fun z:ℝ×C=>P z.1 z.2))
 (B:ℝ→C→ℝ)(τ:ℝ×C→ℝ)(E:(ℝ×C)≃ₜ(ℝ×C))
 (es:ContMDiff Z₂ Z₂ ∞ E)(bk:ContMDiff Z₂ Z₂ ∞ E.symm)
 (front:∀s y,E (s,y)=(B s y,P s y))
 (back:∀l y,E.symm (l,y)=(τ (l,y),P (-τ (l,y)) y))
 (increasing:∀y:C,Monotone (fun l:ℝ=>τ (l,y))):
 let h:=fun (t:ℝ)(y:C)=>B t (P (-t) y)
 ∃V:(ℝ×C)≃ₜ(ℝ×C),(∀t y,V (t,y)=(h t y,y)) ∧ (∀l y,V.symm (l,y)=(τ (l,y),y)) ∧
    ContMDiff Z₂ Z₂ ∞ V ∧ ContMDiff Z₂ Z₂ ∞ V.symm ∧ ∀t y,0<deriv (fun s:ℝ=>h s y) t:=by
 classical
 intro h
 let a:=fun z:ℝ×C=>(z.1,P (-z.1) z.2)
 let b:=fun z:ℝ×C=>(z.1,P z.1 z.2)
 have sa:ContMDiff Z₂ Z₂ ∞ a:=contMDiff_fst.prodMk (smooth.comp (contMDiff_fst.neg.prodMk contMDiff_snd))
 have sb:ContMDiff Z₂ Z₂ ∞ b:=contMDiff_fst.prodMk smooth
 have right(t:ℝ)(y:C):P t (P (-t) y)=y:=by rw [←group,add_neg_cancel,zero]
 have left(t:ℝ)(y:C):P (-t) (P t y)=y:=by rw [←group,neg_add_cancel,zero]
 let W:(ℝ×C)≃ₜ(ℝ×C):=
   { toFun:=a
     invFun:=b
     left_inv:=fun z=>Prod.ext rfl (right z.1 z.2)
     right_inv:=fun z=>Prod.ext rfl (left z.1 z.2)
     continuous_toFun:=sa.continuous
     continuous_invFun:=sb.continuous }
 let V:=W.trans E
 have forward(t:ℝ)(y:C):V (t,y)=(h t y,y):=by change E (t,P (-t) y)=(h t y,y);rw [front,right]
 have backward(l:ℝ)(y:C):V.symm (l,y)=(τ (l,y),y):=by
   change b (E.symm (l,y))=_
   rw [back];exact Prod.ext rfl (right (τ (l,y)) y)
 have sv:ContMDiff Z₂ Z₂ ∞ V:=es.comp sa
 have si:ContMDiff Z₂ Z₂ ∞ V.symm:=sb.comp bk
 refine ⟨V,forward,backward,sv,si,?_⟩
 intro t y
 let θ:=fun s:ℝ=>h s y
 let ι:=fun l:ℝ=>τ (l,y)
 let line:=fun s:ℝ=>(s,y)
 have sl:ContMDiff RModel Z₂ ∞ line:=contMDiff_id.prodMk contMDiff_const
 have f:θ=Prod.fst ∘ V ∘ line:=funext (fun s=>(congrArg Prod.fst (forward s y)).symm)
 have g:ι=Prod.fst ∘ V.symm ∘ line:=funext (fun s=>(congrArg Prod.fst (backward s y)).symm)
 have df:DifferentiableAt ℝ θ t:=by
   have s:ContMDiff RModel RModel ∞ θ:=f.symm ▸ (contMDiff_fst.comp (sv.comp sl))
   exact (contMDiffAt_iff_contDiffAt.mp (s t)).differentiableAt (by simp)
 have dg:DifferentiableAt ℝ ι (θ t):=by
   have s:ContMDiff RModel RModel ∞ ι:=g.symm ▸ (contMDiff_fst.comp (si.comp sl))
   exact (contMDiffAt_iff_contDiffAt.mp (s (θ t))).differentiableAt (by simp)
 have idc:ι ∘ θ=id:=by
   funext s
   have recovered:=V.symm_apply_apply (s,y)
   rw [forward,backward] at recovered
   exact congrArg Prod.fst recovered
 have dd:deriv ι (θ t)*deriv θ t=1:=by
   have hd:HasDerivAt (ι ∘ θ) (deriv ι (θ t)*deriv θ t) t:=dg.hasDerivAt.comp t df.hasDerivAt
   rw [idc] at hd
   exact hd.unique (hasDerivAt_id' t)
 have nonneg:0≤deriv ι (θ t):=(increasing y).deriv_nonneg
 have sg:0<deriv ι (θ t)*deriv θ t:=by rw [dd];exact zero_lt_one
 exact pos_of_mul_pos_right sg nonneg
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_ordered_stationary_normal_reference_has_a_smooth_original_fixed_angle_time_reparametrization_with_strictly_positive_derivative_everywhere
