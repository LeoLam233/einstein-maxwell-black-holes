import C30RSeatEndsActualTimeWindowIntegral
import C30RSeatEndsSmoothPhysicalTime
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology Interval Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section

/-- Whole-line clock integration in a true coordinate room: different points
may have arbitrarily different exit times.  Only one locally uniform time
window is used when differentiating any given point. -/
theorem locally_settled_real_stationary_gate_has_a_jointly_smooth_renormalized_whole_time_integral_in_its_true_finite_dimensional_parameters
    {V:Type}[NormedAddCommGroup V][NormedSpace ℝ V][ProperSpace V]
    (K:V×ℝ→ℝ)(O:Set V)(ho:IsOpen O)(x:V)(xo:x∈O)
    (smooth:∀y∈O,∀s:ℝ,ContDiffAt ℝ ∞ K (y,s))
    (T:ℝ)(tp:0≤T)
    (ends:∀ᶠ y in 𝓝 x,∀s∉Icc (-T) T,K (y,s)=clipAtPhysicalRadius 1 s):
    ContDiffAt ℝ ∞ (fun y=>∫s:ℝ,K (y,s)-clipAtPhysicalRadius 1 s) x:=by
  let c:=clipAtPhysicalRadius 1
  let J:=Icc (-T) T
  have order:-T≤T:=by linarith
  let K₀:=fun y:V=>∫ s in -T..T,K (y,s)
  have ks:ContDiffAt ℝ ∞ K₀ x:=
    (sheet_native_smooth_parameter_integral_on_open (-T) T order K O ho (fun y h s _=>smooth y h s) x xo).contDiffAt (ho.mem_nhds xo)
  apply (ks.sub (contDiffAt_const (c:=∫s in -T..T,c s))).congr_of_eventuallyEq
  filter_upwards [ends,ho.mem_nhds xo] with y h yo
  let g:=fun s:ℝ=>K (y,s)-c s
  have supp:∀s∉J,g s=0:=fun s out=>sub_eq_zero.mpr (h s out)
  have kg:Continuous (fun s:ℝ=>K (y,s)):=continuous_iff_continuousAt.mpr (fun s=>(smooth y yo s).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  have cc:Continuous c:=physical_radius_clip_continuous 1
  calc
    (∫s:ℝ,g s)=∫s in J,g s:=(setIntegral_eq_integral_of_forall_compl_eq_zero supp).symm
    _=∫s in -T..T,g s:=by rw [intervalIntegral.integral_of_le order];exact integral_Icc_eq_integral_Ioc
    _=(∫s in -T..T,K (y,s))-(∫s in -T..T,c s):=intervalIntegral.integral_sub (kg.intervalIntegrable _ _) (cc.intervalIntegrable _ _)

/-- In the original time/angle product, smoothness of the measured affine
receipt gives the smoothness of the entire regularized clock, not just its
positive fibre derivative. There is no arbitrary angular regularity of an
auxiliary chosen mark. -/
theorem smooth_original_material_affine_motion_and_local_time_exit_pay_a_jointly_smooth_stationary_clock_in_its_real_sheet_atlas
    {A:Type}{X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][ProperSpace A][TopologicalSpace X][ChartedSpace A X]
    [IsManifold 𝓘(ℝ,A) ∞ X](B:ℝ→X→ℝ×ℝ)
    (bs:ContMDiff (RModel.prod 𝓘(ℝ,A)) (RModel.prod RModel) ∞ (fun w:ℝ×X=>B w.1 w.2))
    (pos:∀s y,0<(B s y).2)(gate:ℝ→ℝ)(gs:ContDiff ℝ ∞ gate)
    (w:ℝ×X)(T:ℝ)(tp:0≤T)
    (exit:∀ᶠ z:ℝ×X in 𝓝 w,∀s∉Icc (-T) T,gate (readLift (B s z.2) z.1)=clipAtPhysicalRadius 1 s):
    ContMDiffAt (RModel.prod 𝓘(ℝ,A)) RModel ∞
      (fun z:ℝ×X=>∫s:ℝ,gate (readLift (B s z.2) z.1)-clipAtPhysicalRadius 1 s) w:=by
  let I:=𝓘(ℝ,A);let J:=RModel.prod I
  let e:=chartAt A w.2
  let V:=ℝ×A
  let src:=fun p:ℝ×X=>(p.1,e p.2)
  let invRoom:=fun p:V=>(p.1,e.symm p.2)
  let O:Set V:=univ ×ˢ e.target
  have os:IsOpen O:=isOpen_univ.prod e.open_target
  have cen:w.2∈e.source:=mem_chart_source A w.2
  have sc:src w∈O:=⟨mem_univ _,e.map_source cen⟩
  have back:invRoom (src w)=w:=Prod.ext rfl (e.left_inv cen)
  have rsm(y:V)(hy:y∈O):ContMDiffAt 𝓘(ℝ,V) J ∞ invRoom y:=by
    have eu:ContMDiffAt I I ∞ e.symm y.2:=(contMDiffOn_chart_symm (I:=I) (x:=w.2) y.2 hy.2).contMDiffAt (e.open_target.mem_nhds hy.2)
    have s:ContMDiffAt 𝓘(ℝ,V) I ∞ Prod.snd y:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have r:ContMDiffAt 𝓘(ℝ,V) RModel ∞ Prod.fst y:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    exact r.prodMk (eu.comp y s)
  have ssm:ContMDiffAt J 𝓘(ℝ,V) ∞ src w:=by
    have es:ContMDiffAt I I ∞ e w.2:=(contMDiffOn_chart (I:=I) (x:=w.2) w.2 cen).contMDiffAt (e.open_source.mem_nhds cen)
    exact (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,es.comp w contMDiffAt_snd⟩
  let K:=fun p:V×ℝ=>gate (readLift (B p.2 (invRoom p.1).2) p.1.1)
  have sm(y:V)(inO:y∈O)(s:ℝ):ContDiffAt ℝ ∞ K (y,s):=by
    let D:=𝓘(ℝ,V×ℝ)
    have a:ContMDiffAt D 𝓘(ℝ,V) ∞ Prod.fst (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have t:ContMDiffAt D RModel ∞ Prod.snd (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have r:ContMDiffAt D RModel ∞ (fun p:V×ℝ=>p.1.1) (y,s):=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.comp _ contDiffAt_fst)
    have angle₀:ContMDiffAt 𝓘(ℝ,V) I ∞ (fun m:V=>(invRoom m).2) y:=(rsm y inO).snd
    have y_at:ContMDiffAt D I ∞ (fun p:V×ℝ=>(invRoom p.1).2) (y,s):=angle₀.comp (f:=Prod.fst) (y,s) a
    have b:ContMDiffAt D (RModel.prod RModel) ∞ (fun p:V×ℝ=>B p.2 (invRoom p.1).2) (y,s):=bs.contMDiffAt.comp (y,s) (t.prodMk y_at)
    have val:ContMDiffAt D RModel ∞ (fun p:V×ℝ=>readLift (B p.2 (invRoom p.1).2) p.1.1) (y,s):=(r.div₀ b.snd (pos _ _).ne').add b.fst
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_iff_contDiffAt.mpr gs.contDiffAt).comp (y,s) val)
  have vt:Tendsto invRoom (𝓝 (src w)) (𝓝 w):=by
    have ht := (rsm (src w) sc).continuousAt.tendsto
    rw [back] at ht; exact ht
  have win:∀ᶠ y:V in 𝓝 (src w),∀s∉Icc (-T) T,K (y,s)=clipAtPhysicalRadius 1 s:=vt.eventually exit
  have inChart:=locally_settled_real_stationary_gate_has_a_jointly_smooth_renormalized_whole_time_integral_in_its_true_finite_dimensional_parameters K O os (src w) sc sm T tp win
  apply ((contMDiffAt_iff_contDiffAt.mpr inChart).comp w ssm).congr_of_eventuallyEq
  have st:∀ᶠ p:ℝ×X in 𝓝 w,p.2∈e.source:=continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds cen)
  filter_upwards [st] with p h
  change (∫s:ℝ,gate (readLift (B s p.2) p.1)-clipAtPhysicalRadius 1 s)=(∫s:ℝ,gate (readLift (B s (e.symm (e p.2))) p.1)-clipAtPhysicalRadius 1 s)
  rw [e.left_inv h]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.smooth_original_material_affine_motion_and_local_time_exit_pay_a_jointly_smooth_stationary_clock_in_its_real_sheet_atlas
