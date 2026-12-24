import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3
import Mathlib.Topology.Compactness.Compact
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Metric Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology BigOperators Matrix.Norms.Elementwise ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

/-- The real time covector is not assumed dual-timelike on a whole room. Only
its value on the very same completed zero screen is used. Compactness of
the genuine parameter interval and the signed tensor in its original room
then pay one width for all sharp parameters, including s=0. -/
theorem the_true_jointly_smooth_signed_non_degenerate_sharp_metric_and_its_actual_log_time_covector_have_a_single_negative_dual_margin_on_one_real_neighborhood_of_the_same_corner
    (g:ℝ→Cov2)(x:E)(a:Ix4→ℝ)
    (sm:∀s∈Icc (0:ℝ) 1,∀i j:Ix4,ContinuousAt (fun z:ℝ×E=>g z.1 z.2 i j) (s,x))
    (valid:∀s∈Icc (0:ℝ) 1,(g s x).det<0∧c30rTod5ActualClockDualSquare (g s x) a<0):
    ∃c>0,∃V:Set E,IsOpen V∧x∈V∧∀s∈Icc (0:ℝ) 1,∀z∈V,
       (g s z).det<0∧c30rTod5ActualClockDualSquare (g s z) a≤-c:=by
  classical
  let I:=Icc (0:ℝ) 1
  let F:=fun z:ℝ×E=>((g z.1 z.2,a):C30RTod5ActualClockPair)
  let P:=fun s:ℝ=>F (s,x)
  have fc(s:ℝ)(hs:s∈I):ContinuousAt F (s,x):=by
    apply ContinuousAt.prodMk _ continuousAt_const
    exact continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>sm s hs i j))
  have pc(s:ℝ)(hs:s∈I):ContinuousAt P s:=by
    have g:ContinuousAt (fun t:ℝ=>(t,x)) s:=continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (f:=fun t:ℝ=>(t,x)) (g:=F) (x:=s) (fc s hs) g
  have k:IsCompact I:=isCompact_Icc
  obtain ⟨c,cp,ε,ep,stable⟩:=c30rTod5_one_compact_inner_model_clock_room_pays_the_same_scaled_physical_inverse_margin I k P (fun s hs=>(pc s hs).continuousWithinAt) valid
  let V₀:= {z:ℝ×E|dist (F z) (P z.1)<ε}
  have near(s:ℝ)(hs:s∈I):V₀∈𝓝 s ×ˢ 𝓝 x:=by
    rw [←nhds_prod_eq]
    have f2:ContinuousAt (fun z:ℝ×E=>P z.1) (s,x):=
      ContinuousAt.comp (f:=fun z:ℝ×E=>z.1) (g:=P) (x:=(s,x)) (pc s hs) continuousAt_fst
    have h:ContinuousAt (fun z:ℝ×E=>dist (F z) (P z.1)) (s,x):=(fc s hs).dist f2
    exact h.tendsto.eventually (Iio_mem_nhds (by simpa [P] using ep : dist (F (s,x)) (P s)<ε))
  have tube:=k.mem_nhdsSet_prod_of_forall near
  obtain ⟨U,hU,V,hV,inc⟩:=Filter.mem_prod_iff.mp tube
  obtain ⟨V',V'V,vopen,xv⟩:=_root_.mem_nhds_iff.mp hV
  refine ⟨c,cp,V',vopen,xv,?_⟩
  intro s hs z hz
  have su:s∈U:=mem_of_mem_nhds ((nhds_le_nhdsSet hs) hU)
  exact stable s hs (F (s,z)) (inc ⟨su,V'V hz⟩)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_jointly_smooth_signed_non_degenerate_sharp_metric_and_its_actual_log_time_covector_have_a_single_negative_dual_margin_on_one_real_neighborhood_of_the_same_corner
