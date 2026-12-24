import _native_ldh_flux_15.C30RSeatFluxPhysicalInput
import integration_tod3.RestActualOriginalOrbitGammaTail

/-! The weak slope on the *measured original optical quotient metric* gives
the induced rescaled metric limit, rather than using that limit as a premise. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic RestNewton SpinEnd EMClassification.PairedFlux StationaryRicci
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

structure ActualGraphOnMeasuredOpticalMetric
    (γ h:SpinRealMatrix) (L n:ℝ) (X:V3) (A r:ℝ):Prop where
  chart:∃(G:SpinRealMatrix) (V v Xcart:V3) (w:ℝ),0<w ∧
    γ=L^2 • G ∧ G.mulVec v=V ∧ (∀i,|V i|≤A*r^(-(2:ℝ)+1/24)) ∧
    (∀i j,h i j=G i j-V i*V j) ∧ Xcart=(-(L*w^2)) • v ∧ n=L*w ∧
    (1-dot3 V v)*w^2=1 ∧ X=(actualSpinCoframe h).mulVec Xcart

theorem original_critical_ADM_optical_metric_converges_on_every_escaping_filter
    {V:Set SpaceTimeModel} {C:RestActualStationaryChart V} {τ S:ℝ}
    (D:RestActualCriticalPhysicalData C τ S)
    (tail:∀x:SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    {Y:Type*}{f:Filter Y}(y:Y→SpaceModel) (far:Tendsto (fun j=>‖y j‖) f atTop):
    Tendsto (fun j=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ (y j)))
      f (𝓝 (1:SpinRealMatrix)) := by
  obtain ⟨R,K,_,data⟩:=rest_actual_same_physical_orbit_gamma_log_first_jet D tail
  let r:=fun j=>‖y j‖
  have cost:Tendsto (fun j=>K*((1+Real.log (r j))/(r j)^2)) f (𝓝 0):=by
    have v:=((rest_actual_log_over_radius_zero.comp far).mul (tendsto_inv_atTop_zero.comp far)).const_mul K
    rw [zero_mul,mul_zero] at v
    exact v.congr (fun j=>by dsimp only [Function.comp_apply,r];ring)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cost
    (Eventually.of_forall (fun j=>abs_nonneg _))
  filter_upwards [far.eventually_gt_atTop R] with j hj
  simpa only [restActualOrbitDelta,Matrix.one_apply] using (data (y j) hj i k).1

theorem native_weak_graph_on_the_same_optical_metric_has_the_true_induced_metric_limit
    {Y:Type*}{f:Filter Y} (γ h:Y→SpinRealMatrix)(r L n:Y→ℝ)(X:Y→V3)(A:ℝ)
    (far:Tendsto r f atTop) (ratio:Tendsto (fun j=>L j/r j) f (𝓝 1))
    (opt:Tendsto γ f (𝓝 (1:SpinRealMatrix)))
    (graph:∀ᶠj in f,ActualGraphOnMeasuredOpticalMetric (γ j) (h j) (L j) (n j) (X j) A (r j)):
    Tendsto (fun j=>(L j)^2 • h j) f (𝓝 (1:SpinRealMatrix)) ∧
      ∀ᶠj in f,ActualOriginalWeakGraphForSharpSpinRimAt (h j) (L j) (n j) (X j) A (r j) := by
  let rate:=fun j=>2*|A| *(r j)^(-(23:ℝ)/24)
  have rate0:Tendsto rate f (𝓝 0):=by
    have rr:=(_root_.tendsto_rpow_neg_atTop (by norm_num:0<(23:ℝ)/24)).comp far
    have z:=rr.const_mul (2*|A|)
    simpa only [rate,mul_zero,neg_div,Function.comp_apply] using z
  have limsq:Tendsto (fun j=>(rate j)^2) f (𝓝 0):=by simpa only [zero_pow (by decide:2≠0)] using rate0.pow 2
  have hl:∀ᶠj in f,0≤L j ∧ L j≤2*r j:=by
    filter_upwards [far.eventually_ge_atTop 1,ratio.eventually_const_lt (by norm_num:(0:ℝ)<1),ratio.eventually_le_const (by norm_num:(1:ℝ)<2)] with j rj lo hi
    have pos:0<r j:=zero_lt_one.trans_le rj
    exact ⟨by simpa only [zero_mul] using ((lt_div_iff₀ pos).mp lo).le,(div_le_iff₀ pos).mp hi⟩
  have price:∀i k:Ix3,∀ᶠj in f,|((L j)^2 • h j) i k-γ j i k|≤(rate j)^2:=by
    intro i k
    filter_upwards [graph,hl,far.eventually_ge_atTop 1] with j gj ll rj
    have rp:0<r j:=zero_lt_one.trans_le rj
    obtain ⟨G,V,v,Xcart,w,_,gg,_,vb,hm,_,_,_,_⟩:=gj.chart
    have pay(z:Ix3):|L j*V z|≤rate j:=by
      rw [abs_mul,abs_of_nonneg ll.1]
      calc _≤(2*r j)*(|A| *(r j)^(-(2:ℝ)+1/24)):=mul_le_mul ll.2
              ((vb z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg rp.le _))) (abs_nonneg _) (by positivity)
           _=(2*|A|)*((r j)^(1:ℝ)*(r j)^(-(2:ℝ)+1/24)):=by rw [Real.rpow_one];ring
           _=rate j:=by rw [←Real.rpow_add rp];unfold rate;congr 2 <;> norm_num
    have diff:((L j)^2 • h j) i k-γ j i k= -((L j*V i)*(L j*V k)):=by
      rw [gg];change (L j)^2*h j i k-(L j)^2*G i k=_;rw [hm];ring
    rw [diff,abs_neg,abs_mul,pow_two]
    exact mul_le_mul (pay i) (pay k) (abs_nonneg _) (by dsimp only [rate];positivity)
  have d:Tendsto (fun j=>(L j)^2 • h j-γ j) f (𝓝 0):=by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    change Tendsto (fun j=>‖(((L j)^2 • h j) i k-γ j i k)-0‖) f (𝓝 0)
    simp only [sub_zero,Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limsq
      (Eventually.of_forall (fun _=>abs_nonneg _)) (price i k)
  have hh:=d.add opt
  have out:Tendsto (fun j=>(L j)^2 • h j) f (𝓝 (1:SpinRealMatrix)):=by
    simpa only [sub_add_cancel,zero_add] using hh
  have invc:ContinuousAt Ring.inverse ((1:SpinRealMatrix).det):=by
    rw [Matrix.det_one,show (Ring.inverse:ℝ→ℝ)=(fun x:ℝ=>x⁻¹) from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have invlim:Tendsto (fun j=>(γ j)⁻¹) f (𝓝 (1:SpinRealMatrix)):=by
    have v:=(continuousAt_matrix_inv (1:SpinRealMatrix) invc).tendsto.comp opt
    simpa only [Function.comp_def,inv_one] using v
  have inv:∀ᶠj in f,∀i k,|((γ j)⁻¹) i k|≤2:=by
    rw [eventually_all];intro i;rw [eventually_all];intro k
    have v:=(tendsto_pi_nhds.mp (tendsto_pi_nhds.mp invlim i) k).abs
    apply v.eventually_le_const
    by_cases eq:i=k
    · subst k;simp
    · simp [Matrix.one_apply,eq]
  have dt:Tendsto (fun j=>(γ j).det) f (𝓝 (1:ℝ)):=by
    have v:=((continuous_id.matrix_det : Continuous (Matrix.det : SpinRealMatrix→ℝ)).continuousAt.tendsto.comp opt)
    simpa only [Function.comp_def,id_eq,Matrix.det_one] using v
  refine ⟨out,?_⟩
  filter_upwards [graph,inv,dt.eventually_ne one_ne_zero] with j gj ij dn
  obtain ⟨G,V,v,Xcart,w,wp,gg,gv,vb,hm,xr,nr,cx,xt⟩:=gj.chart
  exact ⟨G,γ j,V,v,Xcart,w,wp,isUnit_iff_ne_zero.mpr dn,ij,gg,gv,vb,hm,xr,nr,cx,xt⟩

#print axioms original_critical_ADM_optical_metric_converges_on_every_escaping_filter
#print axioms native_weak_graph_on_the_same_optical_metric_has_the_true_induced_metric_limit
end
end EMClassification.Tod3.C30RSeatFlux