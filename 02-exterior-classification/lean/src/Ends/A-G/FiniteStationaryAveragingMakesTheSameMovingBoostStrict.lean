import C30RSeatEndsSmoothWholeClock
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
set_option maxHeartbeats 0
variable {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]

/-- A finite average of the same genuine moving normal boost changes
only the normalization of the two null axes. It is smooth in the true
angular manifold, and its corrected boost time has a uniform STRICT
positive speed on the whole material orbit, not just at a return.
This is a degree/collar input; it does not presume a constant surface
gravity or an angular period. -/
theorem one_finite_advance_of_the_actual_smooth_additive_normal_boost_on_its_own_angular_surface_pays_a_smooth_reciprocal_gauge_and_an_exact_uniform_positive_all_time_speed
    (P:ℝ→X→X)(b:ℝ→X→ℝ)(bs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ (fun z:ℝ×X=>b z.1 z.2))
    (add:∀s t x,b (s+t) x=b s x+b t (P s x))
    (advance:∃T>0,∀x,1<b T x):
    ∃(T:ℝ)(w:X→ℝ),0<T ∧ ContMDiff 𝓘(ℝ,ℝ×ℝ) RModel ∞ w ∧
      (∀x,w x=-(∫t in (0:ℝ)..T,b t x)/T) ∧
      ∀x s,let speed:=b T (P s x)/T
        HasDerivAt (fun r:ℝ=>b r x+w x-w (P r x)) speed s ∧ 1/T<speed:=by
  classical
  obtain ⟨T,hT,step⟩:=advance
  let I:=𝓘(ℝ,ℝ×ℝ)
  let w:=fun x:X=> -(∫t in (0:ℝ)..T,b t x)/T
  have smooth:ContMDiff I RModel ∞ w:=by
    intro x
    let e:=chartAt (ℝ×ℝ) x
    let K:=fun z:(ℝ×ℝ)×ℝ=>b z.2 (e.symm z.1)
    have base:x∈e.source:=mem_chart_source _ x
    have chartS:ContMDiffAt I I ∞ e x:=(contMDiffOn_chart (I:=I) (x:=x) x base).contMDiffAt (e.open_source.mem_nhds base)
    have written(y:ℝ×ℝ)(hy:y∈e.target)(s:ℝ):ContDiffAt ℝ ∞ K (y,s):=by
      let IV:=𝓘(ℝ,(ℝ×ℝ)×ℝ)
      have f:ContMDiffAt IV I ∞ Prod.fst (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
      have t:ContMDiffAt IV RModel ∞ Prod.snd (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
      have a:ContMDiffAt I I ∞ e.symm y:=(contMDiffOn_chart_symm (I:=I) (x:=x) y hy).contMDiffAt (e.open_target.mem_nhds hy)
      exact contMDiffAt_iff_contDiffAt.mp ((bs _).comp (y,s) (t.prodMk (a.comp _ f)))
    have ds:ContDiffAt ℝ ∞ (fun y=>∫s in (0:ℝ)..T,K (y,s)) (e x):=(sheet_native_smooth_parameter_integral_on_open 0 T hT.le K e.target e.open_target (fun y hy s _=>written y hy s) _ (e.map_source base)).contDiffAt (e.open_target.mem_nhds (e.map_source base))
    have n:ContDiffAt ℝ ∞ (fun y=>-(∫s in (0:ℝ)..T,K (y,s))/T) (e x):=ds.neg.div_const T
    apply ((contMDiffAt_iff_contDiffAt.mpr n).comp x chartS).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem base] with z hz
    change -(∫s in (0:ℝ)..T,b s z)/T=-(∫s in (0:ℝ)..T,b s (e.symm (e z)))/T
    rw [e.left_inv hz]
  have bc(x:X):Continuous (fun t:ℝ=>b t x):=bs.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨T,w,hT,smooth,fun _=>rfl,?_⟩
  intro x s speed
  let f:=fun t:ℝ=>b t x
  let A:=fun t:ℝ=>∫r in (0:ℝ)..t,f r
  have fc:Continuous f:=bc x
  have primitive(t:ℝ):HasDerivAt A (f t) t:=intervalIntegral.integral_hasDerivAt_right (fc.intervalIntegrable ..) fc.stronglyMeasurable.stronglyMeasurableAtFilter fc.continuousAt
  have mean(t:ℝ):b t x+w x-w (P t x)=(A (t+T)-A t-A T)/T:=by
    have shift:(∫r in (0:ℝ)..T,f (r+t))=∫r in t..t+T,f r:=by
      simpa only [zero_add,add_comm T t] using intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=T) f t
    have split:(∫r in (0:ℝ)..T,f (r+t))=T*b t x+∫r in (0:ℝ)..T,b r (P t x):=by
      calc
        _=∫r in (0:ℝ)..T,b t x+b r (P t x):=by
          apply intervalIntegral.integral_congr
          intro r _;exact (congrArg f (add_comm r t)).trans (add t r x)
        _=_:=by rw [intervalIntegral.integral_add (intervalIntegrable_const) ((bc _).intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have adjacent:A t+(∫r in t..t+T,f r)=A (t+T):=intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable ..) (fc.intervalIntegrable ..)
    rw [←shift,split] at adjacent
    change b t x+(-A T/T)-(-(∫r in (0:ℝ)..T,b r (P t x))/T)=_
    field_simp [hT.ne'];linarith
  have rewriteMean:(fun r:ℝ=>b r x+w x-w (P r x))=(fun r:ℝ=>(A (r+T)-A r-A T)/T):=funext mean
  have first:HasDerivAt (fun r:ℝ=>A (r+T)) (f (s+T)) s:=by
    simpa only [Function.comp_def,id_eq,mul_one] using (primitive (s+T)).comp s ((hasDerivAt_id s).add_const T)
  have dv:=(((first.sub (primitive s)).sub_const (A T)).div_const T)
  have vel:(f (s+T)-f s)/T=speed:=by dsimp [f,speed];rw [add];ring
  refine ⟨?_,(div_lt_div_iff_of_pos_right hT).mpr (step _)⟩
  rw [rewriteMean,←vel]
  exact dv
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_finite_advance_of_the_actual_smooth_additive_normal_boost_on_its_own_angular_surface_pays_a_smooth_reciprocal_gauge_and_an_exact_uniform_positive_all_time_speed
