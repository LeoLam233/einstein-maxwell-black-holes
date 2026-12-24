import C30RSeatEndsReferenceInverseFromSpacetime
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- A smooth stationary spacetime inverse gives both differentiable directions
of the genuine zero-time reference branch.  Its inverse is read with ONE fixed
true time in the target, its forward chart with one fixed source time. No
derivative of the height of the actual cut, nor even of the clock offset, is
used to get these reference branches. -/
theorem a_true_smooth_stationary_spacetime_room_has_a_smooth_zero_time_reference_inverse_in_both_native_directions_with_its_actual_two_inverse_derivatives
    {E F HX HQ X Q:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup F][NormedSpace ℝ F][TopologicalSpace HX][TopologicalSpace HQ]
    [TopologicalSpace X][TopologicalSpace Q][ChartedSpace HX X][ChartedSpace HQ Q]
    (I:ModelWithCorners ℝ E HX)(K:ModelWithCorners ℝ F HQ)
    (A:OpenPartialHomeomorph (ℝ×X) (ℝ×Q))(L:ℝ≃ₜℝ)
    (h:X→ℝ)(b:X→Q)(hc:Continuous h)(x:X)(t:ℝ)(xt:(t,x)∈A.source)
    (full:∀w∈A.source,A w=(L w.1+h w.2,b w.2))
    (sm:ContMDiffAt (RModel.prod I) (RModel.prod K) ∞ A (t,x))
    (iv:ContMDiffAt (RModel.prod K) (RModel.prod I) ∞ A.symm (A (t,x))):
    ∃B:OpenPartialHomeomorph X Q,x∈B.source ∧ b x∈B.target ∧ (∀u,B u=b u) ∧
      (∀q,B.symm q=(A.symm (L t+h x,q)).2) ∧
      ContMDiffAt I K ∞ B x ∧ ContMDiffAt K I ∞ B.symm (b x) ∧
      (∀v,mfderiv K I B.symm (b x) (mfderiv I K b x v)=v) ∧
      (∀v,mfderiv I K b x (mfderiv K I B.symm (b x) v)=v):=by
  classical
  obtain ⟨B,bx,bt,_,_,fwd,rev,_⟩:=fixing_one_physical_quotient_clock_in_a_true_stationary_spacetime_tube_constructs_its_zero_time_reference_branch_and_its_actual_opposite_inverse A L h b hc x t xt full
  let s:=L t+h x
  have val:A (t,x)=(s,b x):=full _ xt
  have src:∀ᶠ u in 𝓝 x,(t,u)∈A.source:=(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (A.open_source.mem_nhds xt)
  have forw:ContMDiffAt I K ∞ b x:=by
    have first:ContMDiffAt I (RModel.prod I) ∞ (fun u:X=>(t,u)) x:=contMDiffAt_const.prodMk contMDiffAt_id
    have F:ContMDiffAt I K ∞ (fun u:X=>(A (t,u)).2) x:=contMDiffAt_snd.comp x (sm.comp x first)
    apply F.congr_of_eventuallyEq
    filter_upwards [src] with u hu
    exact (congrArg Prod.snd (full (t,u) hu)).symm
  have back:ContMDiffAt K I ∞ B.symm (b x):=by
    have right:ContMDiffAt (RModel.prod K) (RModel.prod I) ∞ A.symm (s,b x):=val ▸ iv
    have first:ContMDiffAt K (RModel.prod K) ∞ (fun q:Q=>(s,q)) (b x):=contMDiffAt_const.prodMk contMDiffAt_id
    have F:ContMDiffAt K I ∞ (fun q:Q=>(A.symm (s,q)).2) (b x):=contMDiffAt_snd.comp (b x) (right.comp (b x) first)
    exact (funext rev).symm ▸ F
  have ff:(B:X→Q)=b:=funext fwd
  have read:B x=b x:=fwd x
  have left:B.symm (b x)=x:=by rw [←read,B.left_inv bx]
  have lcl :B.symm∘b=ᶠ[𝓝 x] id:=by
    filter_upwards [B.open_source.mem_nhds bx] with u hu
    exact (congrArg B.symm (fwd u).symm).trans (B.left_inv hu)
  have rcl:b∘B.symm=ᶠ[𝓝 (b x)]id:=by
    filter_upwards [B.open_target.mem_nhds bt] with q hq
    exact (fwd (B.symm q)).symm.trans (B.right_inv hq)
  have a:=forw.mdifferentiableAt (by simp)
  have c:=back.mdifferentiableAt (by simp)
  refine ⟨B,bx,bt,fwd,rev,ff.symm ▸ forw,back,?_,?_⟩
  · have chain:=mfderiv_comp x c a
    have identity:=lcl.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_id] at identity
    intro v
    exact congrArg (fun D:E→L[ℝ]E=>D v) (chain.symm.trans identity)
  · have atR:MDifferentiableAt I K b (B.symm (b x)):=left.symm ▸ a
    have chain:=mfderiv_comp (b x) atR c
    have identity:=rcl.mfderiv_eq (I:=K) (I':=K)
    rw [mfderiv_id] at identity
    intro v
    have out:=congrArg (fun D:F→L[ℝ]F=>D v) (chain.symm.trans identity)
    change mfderiv I K b (B.symm (b x)) (mfderiv K I B.symm (b x) v)=v at out
    rwa [left] at out
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_true_smooth_stationary_spacetime_room_has_a_smooth_zero_time_reference_inverse_in_both_native_directions_with_its_actual_two_inverse_derivatives
