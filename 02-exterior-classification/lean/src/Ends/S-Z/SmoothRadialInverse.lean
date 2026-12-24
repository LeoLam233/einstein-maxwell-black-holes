import C30RSeatEndsFiberTimeChart
import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section
/-- A fibre coordinate whose true radial slope does not vanish has a smooth
*joint* inverse. The chosen continuous inverse is kept throughout; the
implicit-function germ is not substituted as a second coordinate map. -/
theorem smooth_stationary_time_with_a_positive_true_ray_derivative_makes_its_existing_full_fibre_homeomorphism_a_jointly_smooth_inverse
    {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]
    {X:Type*}[TopologicalSpace X][ChartedSpace A X][IsManifold 𝓘(ℝ,A) ∞ X]
    (U:ℝ×X→ℝ)(R:ℝ×X→ℝ)(rc:Continuous R)
    (rt:∀ t y,U (R (t,y),y)=t)
    (us:∀ t y,ContMDiffAt (RModel.prod 𝓘(ℝ,A)) RModel ∞ U (R (t,y),y))
    (slope:∀t y,∃v>0,HasDerivAt (fun r:ℝ=>U (r,y)) v (R (t,y))):
    ContMDiff (RModel.prod 𝓘(ℝ,A)) RModel ∞ R:=by
  rintro w
  let I:=𝓘(ℝ,A);let J:=RModel.prod I
  let V:=ℝ×A;let e:=chartAt A w.2
  let f:=fun p:ℝ×X=>(p.1,e p.2)
  let j:=fun p:V=>(p.1,e.symm p.2)
  let y₀:=f w
  have cen:w.2∈e.source:=mem_chart_source A w.2
  have cap:y₀.2∈e.target:=e.map_source cen
  have jr:j y₀=w:=Prod.ext rfl (e.left_inv cen)
  have ey:e.symm y₀.2=w.2:=e.left_inv cen
  have main:ContMDiffAt J 𝓘(ℝ,V) ∞ f w:=by
    have ec:ContMDiffAt I I ∞ e w.2:=(contMDiffOn_chart (I:=I) (x:=w.2) w.2 cen).contMDiffAt (e.open_source.mem_nhds cen)
    exact (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,ec.comp w contMDiffAt_snd⟩
  have ax:ContMDiffAt 𝓘(ℝ,V) I ∞ (fun p:V=>e.symm p.2) y₀:=by
    have rev:ContMDiffAt I I ∞ e.symm y₀.2:=(contMDiffOn_chart_symm (I:=I) (x:=w.2) y₀.2 cap).contMDiffAt (e.open_target.mem_nhds cap)
    have pr:ContMDiffAt 𝓘(ℝ,V) I ∞ Prod.snd y₀:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact rev.comp y₀ pr
  let a:=fun p:V=>R (j p)
  let d:=fun p:V×ℝ=>U (p.2,e.symm p.1.2)-p.1.1
  have ac:ContinuousAt a y₀:=rc.continuousAt.comp (continuousAt_fst.prodMk ax.continuousAt)
  have root:∀ᶠ z in 𝓝 y₀,d (z,a z)=0:=Eventually.of_forall (fun z=>sub_eq_zero.mpr (rt z.1 (e.symm z.2)))
  let q:V×ℝ:=(y₀,a y₀);let D:=𝓘(ℝ,V×ℝ)
  have f₀:ContMDiffAt D 𝓘(ℝ,V) ∞ Prod.fst q:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have f₁:ContMDiffAt D RModel ∞ Prod.snd q:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have xr:ContMDiffAt D I ∞ (fun p:V×ℝ=>e.symm p.1.2) q:=ax.comp (f:=Prod.fst) q f₀
  have ts:ContMDiffAt D RModel ∞ (fun p:V×ℝ=>p.1.1) q:=contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.comp q contDiffAt_fst)
  have u₀:ContMDiffAt J RModel ∞ U (q.2,e.symm q.1.2):=us y₀.1 (e.symm y₀.2)
  have dr:ContDiffAt ℝ ∞ d q:=contMDiffAt_iff_contDiffAt.mp ((u₀.comp q (f₁.prodMk xr)).sub ts)
  obtain ⟨v,vp,s⟩:=slope y₀.1 (e.symm y₀.2)
  have h₁:HasDerivAt (fun z:ℝ=>d (y₀,z)) v q.2:=s.sub_const y₀.1
  have path:HasDerivAt (fun z:ℝ=>(y₀,z)) (0,1) q.2:=(hasDerivAt_const _ y₀).prodMk (hasDerivAt_id _)
  have h₂:HasDerivAt (fun z:ℝ=>d (y₀,z)) (fderiv ℝ d q (0,1)) q.2:=(dr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q.2 path
  have non:fderiv ℝ d q (0,1)≠0:=by rw [h₂.unique h₁];exact vp.ne'
  have h:=WedgeEdge.original_wedge_selected_edge_is_smooth_of_actual_gap d y₀ a dr ac root non
  apply ((contMDiffAt_iff_contDiffAt.mpr h).comp w main).congr_of_eventuallyEq
  have st:∀ᶠ p:ℝ×X in 𝓝 w,p.2∈e.source:=continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds cen)
  filter_upwards [st] with p hp
  change R p=R (p.1,e.symm (e p.2))
  rw [e.left_inv hp]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.smooth_stationary_time_with_a_positive_true_ray_derivative_makes_its_existing_full_fibre_homeomorphism_a_jointly_smooth_inverse
