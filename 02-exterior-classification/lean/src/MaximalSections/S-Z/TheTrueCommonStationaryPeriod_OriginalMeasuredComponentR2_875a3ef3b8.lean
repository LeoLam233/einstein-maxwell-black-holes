import C30RSeatEndsSmoothWholeClock
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_FIRST_FDERIV_R4
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace EMClassification.Tod4
open C30RSeatEnds Set Filter Function Topology MeasureTheory
open scoped Topology ContDiff Manifold Interval
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)

def c30rTod5ActualPositivePeriodAngularMean
    {Y:Type*}(P:ℝ→Y→Y)(T:ℝ)(f:Y→ℝ)(y:Y):ℝ:=
  (∫ t in (0:ℝ)..T,f (P t y))/T

/-- The average uses the real common angular period itself. It neither
changes the stationary action nor assumes that an elliptic kernel is
one dimensional. -/
theorem c30rTod5_the_positive_original_stationary_period_pays_one_smooth_invariant_positive_average_on_the_same_actual_angle
    {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
    (P:ℝ→Y→Y)(T:ℝ)(Tp:0<T)
    (Padd:∀s t y,P (s+t) y=P s (P t y))(Pperiod:∀y,P T y=y)
    (Ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×Y=>P z.1 z.2))
    (f:Y→ℝ)(fs:ContMDiff I₂ RModel ∞ f)(fp:∀y,0<f y) :
    let A:=c30rTod5ActualPositivePeriodAngularMean P T f
    ContMDiff I₂ RModel ∞ A ∧ (∀ y,0<A y) ∧ ∀s y,A (P s y)=A y := by
  classical
  intro A
  let h:=fun z:ℝ×Y=>f (P z.1 z.2)
  have hs:ContMDiff (RModel.prod I₂) RModel ∞ h:=fs.comp Ps
  have smooth:ContMDiff I₂ RModel ∞ A:=by
    intro x
    let e:=chartAt Ω x
    let K:=fun z:Ω×ℝ=>h (z.2,e.symm z.1)
    have base:x∈e.source:=mem_chart_source _ _
    have es:ContMDiffAt I₂ I₂ ∞ e x:=((contMDiffOn_chart (I:=I₂) (x:=x) (n:=∞)).contMDiffAt (e.open_source.mem_nhds base))
    have written(y:Ω)(hy:y∈e.target)(s:ℝ):ContDiffAt ℝ ∞ K (y,s):=by
      let M:=𝓘(ℝ,Ω×ℝ)
      have pf:ContMDiffAt M I₂ ∞ Prod.fst (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
      have pt:ContMDiffAt M RModel ∞ Prod.snd (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
      have iH:ContMDiffAt I₂ I₂ ∞ e.symm y:=
        (contMDiffOn_chart_symm (I:=I₂) (x:=x) (n:=∞)).contMDiffAt (e.open_target.mem_nhds hy)
      exact contMDiffAt_iff_contDiffAt.mp ((hs _).comp (y,s) (pt.prodMk (iH.comp _ pf)))
    have p:e x∈e.target:=e.map_source base
    have avg:ContDiffAt ℝ ∞ (fun y=>∫s in (0:ℝ)..T,K (y,s)) (e x):=
      (sheet_native_smooth_parameter_integral_on_open 0 T Tp.le K e.target e.open_target
        (fun y hy s _=>written y hy s) _ p).contDiffAt (e.open_target.mem_nhds p)
    have as:ContMDiffAt I₂ RModel ∞ (fun y=> (∫s in (0:ℝ)..T,K (y,s))/T) (e x):=
      contMDiffAt_iff_contDiffAt.mpr (avg.div_const T)
    apply (as.comp x es).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem base] with y Y
    change (∫s in (0:ℝ)..T,h (s,y))/T=(∫s in (0:ℝ)..T,h (s,e.symm (e y)))/T
    rw [e.left_inv Y]
  refine ⟨smooth,?_,?_⟩
  · intro y
    let v:=fun t:ℝ=>h (t,y)
    have vc:Continuous v:=hs.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨z,zR,low⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_isMinOn ⟨0,⟨le_rfl,Tp.le⟩⟩ vc.continuousOn
    have p:0<v z:=fp _
    have val:(∫s in (0:ℝ)..T,v z)≤∫s in (0:ℝ)..T,v s:=
      intervalIntegral.integral_mono_on Tp.le intervalIntegrable_const (vc.intervalIntegrable ..) (fun s S=>low S)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at val
    exact div_pos ((mul_pos Tp p).trans_le val) Tp
  · intro s y
    let v:=fun t:ℝ=>f (P t y)
    have period:Function.Periodic v T:=fun t=>congrArg f ((Padd t T y).trans (congrArg (P t) (Pperiod y)))
    have eq : (∫r in (0:ℝ)..T,f (P r (P s y)))=∫r in (0:ℝ)..T,v (r+s):=by
      apply intervalIntegral.integral_congr
      intro r _
      exact congrArg f ((Padd r s y).symm)
    change (∫r in (0:ℝ)..T,f (P r (P s y)))/T=(∫r in (0:ℝ)..T,v r)/T
    rw [eq]
    have sh : (∫r in (0:ℝ)..T,v (r+s))=∫r in s..s+T,v r:=by
      simpa only [zero_add,add_comm T s] using intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=T) v s
    rw [sh,period.intervalIntegral_add_eq s 0,zero_add]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_positive_original_stationary_period_pays_one_smooth_invariant_positive_average_on_the_same_actual_angle