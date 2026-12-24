import C30RSeatEndsIntrinsicAreaCoordinates
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- Quotienting an actually invertible stationary spacetime tube gives
independently an inverse to the zero-time reference map. Its source is the
slice through the same spacetime chart at one fixed physical clock value.
This proof does not differentiate (or invert) the moving S₁ height map. -/
theorem fixing_one_physical_quotient_clock_in_a_true_stationary_spacetime_tube_constructs_its_zero_time_reference_branch_and_its_actual_opposite_inverse
    {X Q:Type*}[TopologicalSpace X][TopologicalSpace Q]
    (A:OpenPartialHomeomorph (ℝ×X) (ℝ×Q))(L:ℝ≃ₜℝ)
    (h:X→ℝ)(b:X→Q)(hc:Continuous h)(x:X)(t:ℝ)(xt:(t,x)∈A.source)
    (full:∀w∈A.source,A w=(L w.1+h w.2,b w.2)):
    let s:=L t+h x
    ∃B:OpenPartialHomeomorph X Q,x∈B.source ∧ b x∈B.target ∧
      B.source={u|(L.symm (s-h u),u)∈A.source} ∧ B.target={q|(s,q)∈A.target} ∧
      (∀u,B u=b u) ∧ (∀q,B.symm q=(A.symm (s,q)).2) ∧
      ∀q∈B.target,A.symm (s,q)=(L.symm (s-h (B.symm q)),B.symm q):=by
  intro s
  let α:=fun u:X=>(L.symm (s-h u),u);let β:=fun q:Q=>(s,q)
  let U:=α ⁻¹' A.source;let W:=β ⁻¹' A.target
  have ac:Continuous α:=(L.symm.continuous.comp (continuous_const.sub hc)).prodMk continuous_id
  have bc:Continuous β:=continuous_const.prodMk continuous_id
  have point:α x=(t,x):=by
    refine Prod.ext ?_ rfl
    change L.symm ((L t+h x)-h x)=t
    rw [add_sub_cancel_right,L.symm_apply_apply]
  have xu:x∈U:=by change α x∈A.source;rw [point];exact xt
  have fwd(u:X)(hu:u∈U):A (α u)=β (b u):=by
    have read:=full (α u) hu
    change A (α u)=(L (L.symm (s-h u))+h u,b u) at read
    exact read.trans (Prod.ext (by rw [L.apply_symm_apply,sub_add_cancel]) rfl)
  have back(q:Q)(hq:q∈W):α (A.symm (β q)).2=A.symm (β q) ∧ b (A.symm (β q)).2=q:=by
    let z:=A.symm (β q)
    have src:z∈A.source:=A.map_target hq
    have mapped:A z=β q:=A.right_inv hq
    have eq:(L z.1+h z.2,b z.2)=β q:=(full z src).symm.trans mapped
    have a:L z.1+h z.2=s:=congrArg Prod.fst eq
    have b':b z.2=q:=congrArg Prod.snd eq
    refine ⟨Prod.ext ?_ rfl,b'⟩
    change L.symm (s-h z.2)=z.1
    rw [←a,add_sub_cancel_right,L.symm_apply_apply]
  have m(u:X)(hu:u∈U):b u∈W:=by change β (b u)∈A.target;rw [←fwd u hu];exact A.map_source hu
  have m'(q:Q)(hq:q∈W):(A.symm (β q)).2∈U:=(back q hq).1.symm ▸ A.map_target hq
  let B:OpenPartialHomeomorph X Q:=
    { toFun:=b
      invFun:=fun q=>(A.symm (β q)).2
      source:=U
      target:=W
      map_source':=m
      map_target':=m'
      left_inv':=by
        intro u hu
        change (A.symm (β (b u))).2=u
        rw [←fwd u hu,A.left_inv hu]
      right_inv':=fun q hq=>(back q hq).2
      open_source:=A.open_source.preimage ac
      open_target:=A.open_target.preimage bc
      continuousOn_toFun:=by
        have p:ContinuousOn (Prod.snd∘A∘α) U:=continuous_snd.comp_continuousOn (A.continuousOn.comp ac.continuousOn (fun _ hu=>hu))
        exact p.congr (fun u hu=>(congrArg Prod.snd (fwd u hu)).symm)
      continuousOn_invFun:=continuous_snd.comp_continuousOn (A.symm.continuousOn.comp bc.continuousOn (fun _ hq=>hq)) }
  exact ⟨B,xu,m x xu,rfl,rfl,fun _=>rfl,fun _=>rfl,fun q hq=>(back q hq).1.symm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.fixing_one_physical_quotient_clock_in_a_true_stationary_spacetime_tube_constructs_its_zero_time_reference_branch_and_its_actual_opposite_inverse
