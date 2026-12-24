import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C][T2Space C]
local notation "AngleI" => 𝓘(ℝ,Y)
local notation "TimeI" => 𝓘(ℝ,ℝ)

/-- The same original trajectory stays fixed whenever its true velocity
vanishes at a single initial point.  Work in one native chart for short
times and then use the real group law. No external completeness or
periodicity assertion about an invented generator is used. -/
theorem vanishing_of_the_true_chart_velocity_of_a_jointly_smooth_original_stationary_action_is_equivalent_to_the_same_mark_being_fixed_for_every_native_time
    (P:ℝ→C→C)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (joint:ContMDiff (ModelWithCorners.prod TimeI AngleI) AngleI ∞ (fun a:ℝ×C=>P a.1 a.2))(p:C):
    deriv (fun s:ℝ=>chartAt Y p (P s p)) 0=0 ↔ ∀t:ℝ,P t p=p:=by
  constructor
  · intro stop
    let c:=chartAt Y p
    let f:=fun t:ℝ=>P t p
    let θ:=c∘f
    have src:p∈c.source:=mem_chart_source Y p
    have tgt:c p∈c.target:=c.map_source src
    have fp:f 0=p:=zero p
    have θ0:θ 0=c p:=congrArg c fp
    have fsm:ContMDiff TimeI AngleI ∞ f:=joint.comp (contMDiff_id.prodMk contMDiff_const)
    have ps(s:ℝ):ContMDiff AngleI AngleI ∞ (P s):=joint.comp (contMDiff_const.prodMk contMDiff_id)
    have angular(t:ℝ)(h:f t∈c.source):ContDiffAt ℝ ∞ θ t:=contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I:=AngleI) (x:=p)).contMDiffAt (c.open_source.mem_nhds h)).comp t fsm.contMDiffAt)
    have initial:HasDerivAt θ 0 0:=stop ▸ ((angular 0 (fp.symm ▸ src)).differentiableAt (by simp)).hasDerivAt
    have rest(t:ℝ)(ht:f t∈c.source):HasDerivAt θ 0 t:=by
      let A:=c∘P t∘c.symm
      have pj:P t (c.symm (c p))=f t:=by rw [c.left_inv src]
      have inside:(P t ∘ c.symm) (c p)∈c.source:=by
        change P t (c.symm (c p))∈c.source
        rw [pj];exact ht
      have mA:ContDiffAt ℝ ∞ A (c p):=contMDiffAt_iff_contDiffAt.mp (show ContMDiffAt AngleI AngleI ∞ A (c p) from
        ((contMDiffOn_chart (I:=AngleI) (x:=p)).contMDiffAt (c.open_source.mem_nhds inside)).comp _ ((ps t).contMDiffAt.comp _ ((contMDiffOn_chart_symm (I:=AngleI) (x:=p)).contMDiffAt (c.open_target.mem_nhds tgt))))
      let shift:=fun s:ℝ=>s-t
      have sh:HasDerivAt shift 1 t:=(hasDerivAt_id t).sub_const t
      have z:shift t=0:=sub_self t
      have tr:HasDerivAt (θ∘shift) 0 t:=by simpa using (show HasDerivAt θ 0 (shift t) from z.symm ▸ initial).scomp t sh
      have orbitAgree:θ=ᶠ[𝓝 t] A∘(θ∘shift):=by
        have near:Tendsto (f∘shift) (𝓝 t) (𝓝 p):=fp ▸ (fsm.continuous.tendsto 0).comp (z ▸ sh.continuousAt.tendsto)
        filter_upwards [near.eventually (c.open_source.mem_nhds src)] with s hs
        change c (P s p)=c (P t (c.symm (c (f (shift s)))))
        change f (shift s)∈c.source at hs
        rw [c.left_inv hs]
        change c (P s p)=c (P t (P (s-t) p))
        rw [←group, show t+(s-t)=s by ring]
      have e:θ (shift t)=c p:=by rw [z,θ0]
      have h:HasDerivAt (A∘(θ∘shift)) 0 t:=by
        simpa using (show HasFDerivAt A (fderiv ℝ A (c p)) (θ (shift t)) from e.symm ▸ (mA.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t tr
      exact h.congr_of_eventuallyEq orbitAgree
    have n0:∀ᶠ s:ℝ in 𝓝 0,f s∈c.source:=fsm.continuous.continuousAt.eventually (c.open_source.mem_nhds (fp.symm ▸ src))
    obtain ⟨r,rp,V⟩:=Metric.mem_nhds_iff.mp n0
    let W:=Metric.ball (0:ℝ) r
    have w0:(0:ℝ)∈W:=Metric.mem_ball_self rp
    have inner(t:ℝ)(ht:t∈W):P t p=p:=by
      have eq:θ t=θ 0:=(convex_ball (0:ℝ) r).is_const_of_fderivWithin_eq_zero
        (fun s hs=>(rest s (V hs)).differentiableAt.differentiableWithinAt)
        (fun s hs=>by rw [fderivWithin_of_isOpen Metric.isOpen_ball hs];simpa using (rest s (V hs)).hasFDerivAt.fderiv) ht w0
      exact c.injOn (V ht) src (eq.trans θ0)
    let fix:={s:ℝ|P s p=p}
    have closed:IsClosed fix:=isClosed_eq fsm.continuous continuous_const
    have op:IsOpen fix:=by
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      have sub:Tendsto (fun s:ℝ=>s-t) (𝓝 t) (𝓝 0):=by
        have cont : Continuous (fun s:ℝ=>s-t) := continuous_id.sub continuous_const
        simpa only [sub_self] using cont.tendsto t
      filter_upwards [sub.eventually (Metric.ball_mem_nhds 0 rp)] with s hs
      change P s p=p
      calc P s p=P t (P (s-t) p):=by rw [←group];congr 1 <;> ring
           _=p:=by rw [inner _ hs];exact ht
    have all:fix=univ:=(show IsClopen fix from ⟨closed,op⟩).eq_univ ⟨0,zero p⟩
    intro t
    have member:t∈fix:=by rw [all];exact mem_univ t
    exact member
  · intro fixed
    have e:(fun t:ℝ=>chartAt Y p (P t p))=fun _=>chartAt Y p p:=funext (fun t=>congrArg (chartAt Y p) (fixed t))
    rw [e,deriv_const]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.vanishing_of_the_true_chart_velocity_of_a_jointly_smooth_original_stationary_action_is_equivalent_to_the_same_mark_being_fixed_for_every_native_time
