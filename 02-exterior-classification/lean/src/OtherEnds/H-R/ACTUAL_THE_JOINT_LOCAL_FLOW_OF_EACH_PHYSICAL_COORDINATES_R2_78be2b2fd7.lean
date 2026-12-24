import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_LOCAL_EXTENSIONS
import TOD6_OTHER_END_ACTUAL_A_TRUE_SMOOTH_OUTWARD_GENERATOR_WITH_POSITIVE_DERIVATIVE_OF_THE_SAME_CORNER_GAP_HAS_A_JOINT_LOCAL_FLOW_WHOSE_TIME_SIGN_IS_EXACTLY_THE_GAP_SIGN_AT_EVERY_ACTUAL_LIP_START_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem a_true_smooth_autonomous_field_with_a_joint_local_flow_owns_its_composition_law_in_one_common_three_variable_box_without_an_extra_completeness_or_global_flow_assumption
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X:E→E) (P:E×ℝ→E)
    (z:E) (d:ℝ) (dp:0<d) (reg:∀ᶠ x in 𝓝 z,ContDiffAt ℝ 1 X x)
    (pc:ContinuousAt P (z,(0:ℝ)))
    (g:∀x∈ball z d,P (x,0)=x ∧ ∀s∈Ioo (-d) d,HasDerivAt (fun t:ℝ=>P (x,t)) (X (P (x,s))) s):
    ∃r>0,r≤d ∧ ∀x∈ball z r,∀u∈Ioo (-r) r,∀v∈Ioo (-r) r,P (P (x,u),v)=P (x,u+v):=by
  let S:Set E:={q|ContDiffAt ℝ 1 X q}
  have pz:P (z,0)=z:=(g z (mem_ball_self dp)).1
  have tp:Tendsto P (𝓝 (z,(0:ℝ))) (𝓝 z):=by simpa only [pz] using pc.tendsto
  have rect{U:Set E}(h:U∈𝓝 z):∃b>0,∀x∈ball z b,∀s∈Ioo (-b) b,P (x,s)∈U:=by
    obtain ⟨b,pos,B⟩:=Metric.nhds_basis_ball.mem_iff.mp (tp h)
    refine ⟨b,pos,?_⟩
    intro x hx s hs
    apply B
    change max (dist x z) (dist s 0)<b
    exact max_lt_iff.mpr ⟨hx,by rwa [Real.dist_eq,sub_zero,abs_lt]⟩
  obtain ⟨q,qp,gate⟩:=rect (show S∈𝓝 z from reg)
  let a:=min d q
  have ap:0<a:=lt_min dp qp
  obtain ⟨b,bp,land⟩:=rect (ball_mem_nhds z ap)
  let r:=min a b/3
  have rp:0<r:=div_pos (lt_min ap bp) (by norm_num)
  have ra:3*r≤a:=by dsimp [r];linarith [min_le_left a b]
  have rb:3*r≤b:=by dsimp [r];linarith [min_le_right a b]
  have ad:a≤d:=min_le_left d q
  have aq:a≤q:=min_le_right d q
  have rd:r≤d:=by linarith
  let I:=Ioo (-r) r
  have zt:(0:ℝ)∈I:=⟨neg_lt_zero.mpr rp,rp⟩
  refine ⟨r,rp,rd,?_⟩
  intro x hx u hu v hv
  let y:=P (x,u)
  have xr:dist x z<r:=hx
  have xb:x∈ball z b:=show dist x z<b by linarith
  have xq:x∈ball z q:=show dist x z<q by linarith
  have xd:x∈ball z d:=show dist x z<d by linarith
  have yb:y∈ball z a:=land x xb u ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have ya:dist y z<a:=yb
  have yd:y∈ball z d:=show dist y z<d from ya.trans_le ad
  have yq:y∈ball z q:=show dist y z<q from ya.trans_le aq
  let f:=fun s:ℝ=>P (y,s)
  let h:=fun s:ℝ=>P (x,u+s)
  have sh(s:ℝ)(hs:s∈I):u+s∈Ioo (-a) a:=
    ⟨by linarith [hu.1,hs.1],by linarith [hu.2,hs.2]⟩
  have sd(s:ℝ)(hs:s∈I):s∈Ioo (-d) d:=⟨(neg_le_neg rd).trans_lt hs.1,hs.2.trans_le rd⟩
  have fh(s:ℝ)(hs:s∈I):HasDerivAt f (X (f s)) s:=(g y yd).2 s (sd s hs)
  have hh(s:ℝ)(hs:s∈I):HasDerivAt h (X (h s)) s:=by
    have w:=sh s hs
    have clock:HasDerivAt (fun t:ℝ=>u+t) 1 s:=(hasDerivAt_id s).const_add u
    have jet:=(g x xd).2 (u+s) ⟨(neg_le_neg ad).trans_lt w.1,w.2.trans_le ad⟩
    simpa only [one_smul,Function.comp_def] using jet.scomp s clock
  have fS:MapsTo f I S:=fun s hs=>gate y yq s ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hS:MapsTo h I S:=by
    intro s hs
    have w:=sh s hs
    exact gate x xq (u+s) ⟨(neg_le_neg aq).trans_lt w.1,w.2.trans_le aq⟩
  have ex:∀w∈S,∃U∈𝓝 w,∃W:E→E,ContDiffAt ℝ 1 W w ∧ EqOn W X (S∩U):=
    fun w hw=>⟨Set.univ,Filter.univ_mem,X,hw,fun _ _=>rfl⟩
  have initial:f 0=h 0:=by change P (y,0)=P (x,u+0);rw [add_zero];exact (g y yd).1
  exact horizon_actual_slice_ode_unique_with_local_extensions X S isOpen_Ioo isPreconnected_Ioo f h fh hh fS hS ex zt initial hv
end
end EMClassification
#print axioms EMClassification.a_true_smooth_autonomous_field_with_a_joint_local_flow_owns_its_composition_law_in_one_common_three_variable_box_without_an_extra_completeness_or_global_flow_assumption
