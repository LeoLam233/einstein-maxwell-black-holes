import integration_tod3.SpinActualThePhysicalOuterNativeMarkingAndTheSameRadialEstimatesGiveAllUnreflectedEscapeDensityAndAnnihilatorLimits
import integration_tod3.SpinActualTheOriginalGraphWeakMixedHeightAndFirstMetricJetAlreadyForceAnExponentiallyIntegrableGrowingDiracError

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_every_eventual_native_chart_assertion_on_the_marked_end_holds_outside_one_genuine_ADM_coordinate_ball
    (D:ActualSpinEndHeightCover M I) (p:M) (i:I) (R:ℝ)
    (cof:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (P:SpaceModel→Prop) (ev:∀ᶠx in D.markedEndFilter i,P (A.chart p x)):
    ∃R₁≥R,∀y:SpaceModel,R₁≤‖y‖→P y:=by
  obtain ⟨u,h⟩:=(D.eventually_on_same_marked_end i _).1 ev
  refine ⟨max R (Real.exp u),le_max_left _ _,fun y hy=>?_⟩
  have z:=cof y ((le_max_left _ _).trans hy)
  have e:Real.exp u≤‖y‖:=(le_max_right _ _).trans hy
  have far:u≤Real.log ‖y‖:=(Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) e)).2 e
  have ok:=h ((A.chart p).symm y) z.2.1 (z.2.2.symm ▸ far)
  rwa [(A.chart p).right_inv z.1] at ok

theorem actual_spin_the_original_ADM_inverse_sends_every_original_moving_sphere_to_the_true_marked_end_filter
    (D:ActualSpinEndHeightCover M I) (p:M) (i:I) (R:ℝ)
    (cof:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (y:ℝ→SpaceModel) (rad:∀ᶠr in atTop,‖y r‖=r):
    Tendsto (fun r=>(A.chart p).symm (y r)) atTop (D.markedEndFilter i):=by
  apply Filter.tendsto_def.2
  intro B hb
  obtain ⟨u,h⟩:=(D.eventually_on_same_marked_end i _).1 hb
  filter_upwards [rad,eventually_ge_atTop (max R (Real.exp u))] with r eq hi
  have z:=cof (y r) (eq.symm ▸ (le_max_left _ _).trans hi)
  have e:Real.exp u≤r:=(le_max_right _ _).trans hi
  have far:u≤Real.log r:=(Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) e)).2 e
  exact h _ z.2.1 (by rw [z.2.2,eq];exact far)

theorem actual_spin_the_true_weak_conformal_metric_and_the_native_lapse_ratio_already_give_the_rescaled_metric_on_every_moving_ADM_sphere
    (D:ActualSpinEndHeightCover M I) (p:M) (i:I) (R:ℝ) (Λ:M→ℝ)
    (cof:∀y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (lc:∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>Λ ((A.chart p).symm (z r))/r) atTop (𝓝 1))
    (near:Tendsto (fun x j k=>nativeSpinConformalMetric (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x) j k) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (z:ℝ→SpaceModel) (rr:∀ᶠr in atTop,‖z r‖=r):
    Tendsto (fun r=>r^2 • A.metric p (z r)) atTop (𝓝 1):=by
  let ell:=Λ ∘ (A.chart p).symm
  have tr:=actual_spin_the_original_ADM_inverse_sends_every_original_moving_sphere_to_the_true_marked_end_filter D p i R cof z rr
  have valid:∀ᶠr in atTop,z r∈(A.chart p).target:=by
    filter_upwards [rr,eventually_ge_atTop R] with r eq hi
    exact (cof _ (eq.symm ▸ hi)).1
  have lim:Tendsto (fun r=>r/ell (z r)) atTop (𝓝 1):=by
    simpa only [ell,Function.comp_apply,inv_div,inv_one] using (lc z rr).inv₀ (by norm_num)
  have nz:∀ᶠr in atTop,ell (z r)≠0:=by
    filter_upwards [(lc z rr).eventually_ne (by norm_num : (1:ℝ)≠0)] with r h
    exact fun E=>h (by change ell (z r)/r=0;rw [E,zero_div])
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  have u:=((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp near) j)) k).comp tr
  have uf:Tendsto (fun r=>ell (z r)^2 * A.metric p (z r) j k) atTop (𝓝 ((1:SpinRealMatrix) j k)):=by
    apply u.congr';filter_upwards [valid] with r h
    change nativeSpinConformalMetric (A.metric p) ell (A.chart p ((A.chart p).symm (z r))) j k=_
    rw [(A.chart p).right_inv h];rfl
  have v:=(lim.pow 2).mul uf
  have done₁:Tendsto (fun r=>(r/ell (z r))^2*(ell (z r)^2*A.metric p (z r) j k)) atTop (𝓝 ((1:SpinRealMatrix) j k)):=by simpa only [one_pow,one_mul] using v
  apply done₁.congr'
  filter_upwards [nz] with r e
  change _=r^2*A.metric p (z r) j k
  field_simp
#print axioms actual_spin_every_eventual_native_chart_assertion_on_the_marked_end_holds_outside_one_genuine_ADM_coordinate_ball
#print axioms actual_spin_the_original_ADM_inverse_sends_every_original_moving_sphere_to_the_true_marked_end_filter
#print axioms actual_spin_the_true_weak_conformal_metric_and_the_native_lapse_ratio_already_give_the_rescaled_metric_on_every_moving_ADM_sphere
end
end EMClassification.Tod3.SpinEnd