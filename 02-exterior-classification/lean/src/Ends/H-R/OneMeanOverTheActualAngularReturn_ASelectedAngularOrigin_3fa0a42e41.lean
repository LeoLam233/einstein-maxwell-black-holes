import C30RSeatEndsFiniteStationaryAveragingMakesTheSameMovingBoostStrict

open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
variable {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]

/-- The period supplied by the actual label dynamics is kept fixed. Mean
over its one finite time interval. Differentiating an averaged potential
in an arbitrarily recurrent angular direction is not required: equality
on adjacent intervals gives the exact cocycle equation at all times. -/
theorem one_actual_finite_period_whose_normal_gain_is_constant_on_the_true_angular_band_gives_a_smooth_gauge_in_which_every_real_time_has_that_exact_constant_rate
    (P:ℝ→X→X)(b:ℝ→X→ℝ)
    (bs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ (fun w:ℝ×X=>b w.1 w.2))
    (add:∀s t x,b (s+t) x=b s x+b t (P s x))
    (T:ℝ)(tp:0<T)(κ:ℝ)(price:∀x,b T x=κ*T):
    let w:=fun x:X=>(∫t in (0:ℝ)..T,b t x)/T
    ContMDiff 𝓘(ℝ,ℝ×ℝ) RModel ∞ w ∧ ∀s x,b s x+w (P s x)-w x=κ*s:=by
  classical
  intro w
  let I:=𝓘(ℝ,ℝ×ℝ)
  constructor
  · intro x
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
    have ds:ContDiffAt ℝ ∞ (fun y=>∫s in (0:ℝ)..T,K (y,s)) (e x):=
      (sheet_native_smooth_parameter_integral_on_open 0 T tp.le K e.target e.open_target (fun y hy s _=>written y hy s) _ (e.map_source base)).contDiffAt (e.open_target.mem_nhds (e.map_source base))
    apply ((contMDiffAt_iff_contDiffAt.mpr (ds.div_const T)).comp x chartS).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem base] with z hz
    change (∫s in (0:ℝ)..T,b s z)/T=(∫s in (0:ℝ)..T,b s (e.symm (e z)))/T
    rw [e.left_inv hz]
  · intro s x
    have bc(y:X):Continuous (fun t:ℝ=>b t y):=bs.continuous.comp (continuous_id.prodMk continuous_const)
    let f:=fun t:ℝ=>b t x
    let A:=fun t:ℝ=>∫r in (0:ℝ)..t,f r
    have fc:Continuous f:=bc x
    have shift(t h:ℝ):(∫r in (0:ℝ)..h,f (r+t))=∫r in t..t+h,f r:=by
      simpa only [zero_add,add_comm h t] using intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=h) f t
    have adj(t h:ℝ):A t+(∫r in (0:ℝ)..h,f (r+t))=A (t+h):=by
      rw [shift];exact intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable ..) (fc.intervalIntegrable ..)
    have clock:(∫r in (0:ℝ)..s,f (r+T))=A s+s*(κ*T):=by
      calc
        _=∫r in (0:ℝ)..s,f r+κ*T:=by
          apply intervalIntegral.integral_congr
          intro r _;exact (add r T x).trans (congrArg (fun u:ℝ=>f r+u) (price (P r x)))
        _=_:=by rw [intervalIntegral.integral_add (fc.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have move:(∫r in (0:ℝ)..T,f (r+s))=T*b s x+∫r in (0:ℝ)..T,b r (P s x):=by
      calc
        _=∫r in (0:ℝ)..T,b s x+b r (P s x):=by
          apply intervalIntegral.integral_congr
          intro r _;exact (congrArg f (add_comm r s)).trans (add s r x)
        _=_:=by rw [intervalIntegral.integral_add intervalIntegrable_const ((bc _).intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have h:=adj T s
    have g:=adj s T
    rw [clock,add_comm T s] at h
    rw [move] at g
    change b s x+(∫r in (0:ℝ)..T,b r (P s x))/T-A T/T=κ*s
    field_simp [tp.ne'];nlinarith only [h,g]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_actual_finite_period_whose_normal_gain_is_constant_on_the_true_angular_band_gives_a_smooth_gauge_in_which_every_real_time_has_that_exact_constant_rate
