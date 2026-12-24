import C30RSeatEndsTheWeightedFiniteOriginalAffineWindowNormalizesTheWholeMaterialGeneratorWithItsTrueConstantGravityWithoutChangingAnyStationaryTimeOrDiscardingEitherAffineEndR4
import C30RSeatEndsActualTimeWindowIntegral
import C30RSeatEndsGenuineOrientedTimeSheet
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification
noncomputable section

/-- Joint smoothness on the original angle requires only smoothness of the
original affine reading. No derivative estimate uniform over noncompact Killing time
is involved: the averaging interval is the same compact physical time window. -/
theorem the_finite_weighted_original_affine_generator_clock_is_jointly_smooth_on_all_original_times_and_the_true_angular_manifold
 {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
 (K:ℝ×C→ℝ)(reg:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ K)
 (p κ:ℝ)(hp:0<p):
 ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) RModel ∞ (fun z:ℝ×C=>nativeWeightedAffineClock (fun u y=>K (u,y)) p κ z.1 z.2):=by
 classical
 intro z₀
 let I:=𝓘(ℝ,ℝ×ℝ)
 let A:=RModel.prod I
 let V:=ℝ×(ℝ×ℝ)
 let J:=𝓘(ℝ,V)
 let J':=𝓘(ℝ,V×ℝ)
 let e:=chartAt (ℝ×ℝ) z₀.2
 let chart:ℝ×C→V:=fun q=>(q.1,e q.2)
 let O:Set V:=Prod.snd ⁻¹' e.target
 have Oopen:IsOpen O:=e.open_target.preimage continuous_snd
 have zbase:z₀.2∈e.source:=mem_chart_source _ _
 have zt:chart z₀∈O:=e.map_source zbase
 have ch:ContMDiffAt A J ∞ chart z₀:=by
  have f:ContMDiffAt A RModel ∞ Prod.fst z₀:=contMDiffAt_fst
  have h:ContMDiffAt I I ∞ e z₀.2:=(contMDiffOn_chart (I:=I) (x:=z₀.2) _ zbase).contMDiffAt (e.open_source.mem_nhds zbase)
  have t:ContMDiffAt A I ∞ (fun q:ℝ×C=>e q.2) z₀:=h.comp _ contMDiffAt_snd
  exact f.prodMk_space t
 let g:V×ℝ→ℝ:=fun x=>Real.exp (-κ*x.2)*K (x.1.1+x.2,e.symm x.1.2)
 have smooth(x:V)(hx:x∈O)(s:ℝ):ContDiffAt ℝ ∞ g (x,s):=by
  have d:ContMDiffAt I I ∞ e.symm x.2 :=
    (contMDiffOn_chart_symm (I:=I) (x:=z₀.2) _ hx).contMDiffAt (e.open_target.mem_nhds hx)
  have a:ContMDiffAt J' RModel ∞ (fun w:V×ℝ=>w.1.1+w.2) (x,s):=
    contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_fst).add contDiff_snd).contDiffAt
  have b:ContMDiffAt J' I ∞ (fun w:V×ℝ=>w.1.2) (x,s):=
    contMDiffAt_iff_contDiffAt.mpr (contDiff_snd.comp contDiff_fst).contDiffAt
  have arg:ContMDiffAt J' I ∞ (fun w:V×ℝ=>e.symm w.1.2) (x,s):=d.comp (f:=fun w:V×ℝ=>w.1.2) (x,s) b
  have base:ContMDiffAt J' A ∞ (fun w:V×ℝ=>(w.1.1+w.2,e.symm w.1.2)) (x,s):=a.prodMk arg
  have k:ContDiffAt ℝ ∞ (fun w:V×ℝ=>K (w.1.1+w.2,e.symm w.1.2)) (x,s):=contMDiffAt_iff_contDiffAt.mp ((reg _).comp _ base)
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).contDiffAt.mul k
 let N:=∫s in (0:ℝ)..p,Real.exp (-κ*s)
 have ds:ContDiffAt ℝ ∞ (fun y:V=>(∫s in (0:ℝ)..p,g (y,s))/N) (chart z₀):=
   ((sheet_native_smooth_parameter_integral_on_open 0 p hp.le g O Oopen (fun y hy s _=>smooth y hy s) _ zt).contDiffAt (Oopen.mem_nhds zt)).div_const N
 apply ((contMDiffAt_iff_contDiffAt.mpr ds).comp z₀ ch).congr_of_eventuallyEq
 have near:∀ᶠ (q:ℝ×C) in 𝓝 z₀,q.2∈e.source:=continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds zbase)
 filter_upwards [near] with q hq
 change (∫s in (0:ℝ)..p,Real.exp (-κ*s)*K (q.1+s,q.2))/N=(∫s in (0:ℝ)..p,Real.exp (-κ*s)*K (q.1+s,e.symm (e q.2)))/N
 rw [e.left_inv hq]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_finite_weighted_original_affine_generator_clock_is_jointly_smooth_on_all_original_times_and_the_true_angular_manifold
