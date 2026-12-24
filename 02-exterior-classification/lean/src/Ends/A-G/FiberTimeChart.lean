import C30RSeatEndsSheetDomain
open Set Filter Function Topology Metric
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- Strict, filled fibre clocks on an OPEN family of real intervals are
joint topological coordinates, even when the angular base is not metrizable.
Only the REAL variable has to support metric shrinking. -/
theorem open_swept_fibres_and_their_strictly_ordered_shared_time_form_an_actual_joint_homeomorphism
    {C:Type*}[TopologicalSpace C](Ω:Set (ℝ×C))(op:IsOpen Ω)(U:ℝ×C→ℝ)(cont:ContinuousOn U Ω)
    (strict:∀y:C,StrictMonoOn (fun r:ℝ=>U (r,y)) {r:ℝ|(r,y)∈Ω})
    (full:∀y:C,∀t:ℝ,∃r:ℝ,(r,y)∈Ω ∧ U (r,y)=t):
    ∃h:Ω≃ₜ(ℝ×C),(∀w:Ω,h w=(U w.val,w.val.2)) ∧ ∀t y,(h.symm (t,y)).val.2=y:=by
  classical
  choose R member read using full
  have back(x:ℝ×C)(hx:x∈Ω):R x.2 (U x)=x.1:=(strict x.2).injOn (member x.2 (U x)) hx (read x.2 (U x))
  let k:=fun w:ℝ×C=>R w.2 w.1
  have coord:Continuous k:=by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,y⟩
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let r:=R y t
    have rr:(r,y)∈Ω:=member y t
    have rt:U (r,y)=t:=read y t
    let I:Set ℝ:=(fun s:ℝ=>(s,y)) ⁻¹' Ω
    have oi:IsOpen I:=op.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨a,pa,inside⟩:=Metric.mem_nhds_iff.mp (oi.mem_nhds (show r∈I from rr))
    let v:=min a ε/2
    have vp:0<v:=div_pos (lt_min pa ep) (by norm_num)
    have va:v<a:=by dsimp [v];linarith [min_le_left a ε]
    have ve:v<ε:=by dsimp [v];linarith [min_le_right a ε]
    let l:=r-v;let b:=r+v
    have lm:(l,y)∈Ω:=inside (by change dist (r-v) r<a;rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos vp];exact va)
    have bm:(b,y)∈Ω:=inside (by change dist (r+v) r<a;rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos vp];exact va)
    have below:U (l,y)<t:=rt ▸ strict y lm rr (by dsimp [l];linarith)
    have above:t<U (b,y):=rt ▸ strict y rr bm (by dsimp [b];linarith)
    let L:=fun z:ℝ×C=>(l,z.2);let B:=fun z:ℝ×C=>(b,z.2)
    have cl:Continuous L:=continuous_const.prodMk continuous_snd
    have cb:Continuous B:=continuous_const.prodMk continuous_snd
    have ndL:∀ᶠ z:ℝ×C in 𝓝 (t,y),L z∈Ω:=cl.continuousAt.tendsto.eventually (op.mem_nhds lm)
    have ndB:∀ᶠ z:ℝ×C in 𝓝 (t,y),B z∈Ω:=cb.continuousAt.tendsto.eventually (op.mem_nhds bm)
    have sl:ContinuousAt (U ∘ L) (t,y):=((cont (l,y) lm).continuousAt (op.mem_nhds lm)).comp (f:=L) (g:=U) (cl.continuousAt (x:=(t,y)))
    have sb:ContinuousAt (U ∘ B) (t,y):=((cont (b,y) bm).continuousAt (op.mem_nhds bm)).comp (f:=B) (g:=U) (cb.continuousAt (x:=(t,y)))
    have low:∀ᶠ z:ℝ×C in 𝓝 (t,y),U (L z)<z.1:=sl.eventually_lt continuous_fst.continuousAt below
    have high:∀ᶠ z:ℝ×C in 𝓝 (t,y),z.1<U (B z):=continuous_fst.continuousAt.eventually_lt sb above
    filter_upwards [ndL,ndB,low,high] with z hL hB hlow hhigh
    have m:(k z,z.2)∈Ω:=member _ _
    have eq:U (k z,z.2)=z.1:=read _ _
    have lm':l<k z:=by
      by_contra! h
      have bad:U (k z,z.2)≤U (l,z.2):=(strict z.2).monotoneOn m hL h
      change U (l,z.2)<z.1 at hlow;linarith
    have hm':k z<b:=by
      by_contra! h
      have bad:U (b,z.2)≤U (k z,z.2):=(strict z.2).monotoneOn hB m h
      change z.1<U (b,z.2) at hhigh;linarith
    change dist (k z) r<ε
    rw [Real.dist_eq,abs_lt];dsimp [l] at lm';dsimp [b] at hm';constructor <;> linarith
  let h:Ω≃ₜ(ℝ×C):={
    toFun:=fun x=>(U x.val,x.val.2)
    invFun:=fun p=>⟨(k p,p.2),member p.2 p.1⟩
    left_inv:=fun x=>Subtype.ext (Prod.ext (back x.val x.property) rfl)
    right_inv:=fun z=>Prod.ext (read z.2 z.1) rfl
    continuous_toFun:=(continuousOn_iff_continuous_restrict.mp cont).prodMk (continuous_snd.comp continuous_subtype_val)
    continuous_invFun:=(coord.prodMk continuous_snd).subtype_mk _ }
  exact ⟨h,fun _=>rfl,fun _ _=>rfl⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.open_swept_fibres_and_their_strictly_ordered_shared_time_form_an_actual_joint_homeomorphism
