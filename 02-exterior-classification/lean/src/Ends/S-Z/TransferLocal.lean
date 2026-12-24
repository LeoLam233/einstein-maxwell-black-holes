import C30RSeatEndsObserverStatement
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

theorem stationary_oriented_time_continuous (b:Bool):Continuous (orientedStationaryTime b):=by
  cases b
  · exact continuous_neg
  · exact continuous_id
theorem stationary_oriented_time_squared (b:Bool)(s:ℝ):orientedStationaryTime b (orientedStationaryTime b s)=s:=by
  cases b
  · exact neg_neg s
  · rfl

/-- Transfer an actual local receiving reading through the native angular
homeomorphism, even if the invariant set is ONLY a closed subset and is
not a manifold of its own. No continuous extension of the arbitrary
choice of marks on all angles is needed. -/
theorem measured_time_germs_on_one_true_open_angle_chart_restrict_to_neighborhoodwise_continuity_on_any_angular_subset
    {E:Type*}[TopologicalSpace E]{Y:Type*}[NormedAddCommGroup Y]
    (C:Set E)(x:C)(O:Set Y)(N:Set E)(no:IsOpen N)(i:O≃ₜN)(c:O)(cz:c.val=0)(base:(i c).val=x.val)
    (R:Y→E)(read:∀y:O,R y.val=(i y).val)
    (up:Bool)(f:ℝ×C→ℝ×ℝ)(a:ℝ×Y→ℝ×ℝ)
    (lc:∀ᶠ v:ℝ×Y in 𝓝 0,ContinuousAt a v)
    (rec:∀ᶠ v:ℝ×Y in 𝓝 0,∀y:C,y.val=R v.2→f (orientedStationaryTime up v.1,y)=a v):
    ∀ᶠ s:ℝ×C in 𝓝 ((0:ℝ),x),ContinuousAt f s:=by
  classical
  let n:N:=i c
  let lift:C→N:=fun z=>if h:z.val∈N then ⟨z.val,h⟩ else n
  have nn:x.val∈N:=base ▸ (i c).property
  have lval(z:C)(h:z.val∈N):(lift z).val=z.val:=by simp only [lift,dif_pos h]
  have lx:lift x=i c:=Subtype.ext ((lval x nn).trans base.symm)
  have smooth(z:C)(hz:z.val∈N):ContinuousAt lift z:=by
    change Tendsto lift (𝓝 z) (𝓝 (lift z))
    apply tendsto_subtype_rng.mpr
    have l:=continuous_subtype_val.tendsto z
    rw [lval z hz]
    apply l.congr'
    filter_upwards [l.eventually (no.mem_nhds hz)] with w hw
    exact (lval w hw).symm
  let angle:=fun y:C=>(i.symm (lift y)).val
  have am(z:C)(hz:z.val∈N):ContinuousAt angle z:=continuous_subtype_val.continuousAt.comp (i.symm.continuous.continuousAt.comp (smooth z hz))
  have a0:angle x=0:=by change (i.symm (lift x)).val=0;rw [lx,i.symm_apply_apply,cz]
  have rc(z:C)(hz:z.val∈N):R (angle z)=z.val:=by
    change R (i.symm (lift z)).val=z.val
    rw [read,i.apply_symm_apply,lval z hz]
  let j:=fun t:ℝ×C=>(orientedStationaryTime up t.1,angle t.2)
  have jc(t:ℝ×C)(h:t.2.val∈N):ContinuousAt j t:=((stationary_oriented_time_continuous up).continuousAt.comp continuous_fst.continuousAt).prodMk ((am t.2 h).comp continuous_snd.continuousAt)
  have jz:j ((0:ℝ),x)=0:=by
    apply Prod.ext
    · cases up <;> simp [j,orientedStationaryTime]
    · exact a0
  have jump:Tendsto j (𝓝 ((0:ℝ),x)) (𝓝 (0:ℝ×Y)):=jz ▸ (jc ((0:ℝ),x) nn).tendsto
  have near:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),x),z.2.val∈N:=(continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.eventually (no.mem_nhds nn)
  have eq:f=ᶠ[𝓝 ((0:ℝ),x)]a∘j:=by
    filter_upwards [jump.eventually rec,near] with s h n'
    have data:=h s.2 (rc s.2 n').symm
    simpa only [j,stationary_oriented_time_squared,Function.comp_apply,Prod.mk.eta] using data
  filter_upwards [eventually_eventually_nhds.mpr eq,jump.eventually lc,near] with s hs ha hz
  have agree:f=ᶠ[𝓝 s]a∘j:=hs
  exact (ha.comp (jc s hz)).congr agree.symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.measured_time_germs_on_one_true_open_angle_chart_restrict_to_neighborhoodwise_continuity_on_any_angular_subset
