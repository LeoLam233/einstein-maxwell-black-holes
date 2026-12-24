import C30RSeatEndsTheRealIntrinsicChargedHorizonDriftIsSmoothAndEachOfItsTrueOriginalTwoCoordinateReadingsGeneratesARegularLocalAngularFlowR2
import C30RSeatEndsTheActualSmoothAngularDriftOnOneCompactPhysicalLabelHasAUniqueCompleteJointlySmoothFlowFromItsOwnLocalLaunchWindowsR3
open Set Function Filter Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RT" => 𝓘(ℝ,ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C][T2Space C][CompactSpace C]

/-- The original horizon tensor and the actual density suffice to flow the
material drift for arbitrary times on precisely the same compact angle. -/
theorem the_genuine_raised_gaussian_drift_of_the_original_angular_density_has_a_complete_jointly_smooth_flow_with_the_same_velocity_in_all_physical_rooms
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(g:C→ℝ)(gs:ContMDiff PC RT ∞ g):
 ∃(W:(y:C)→TangentSpace PC y)(Φ:C×ℝ→C),
 (∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (g ∘ (chartAt Y i).symm) (chartAt Y i y)) ∧
 ContMDiff (ModelWithCorners.prod PC RT) PC ∞ Φ ∧ (∀x,Φ (x,0)=x) ∧
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W) ∧ ∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t):=by
 obtain ⟨W,ws,read⟩:=the_actual_charged_horizon_density_drift_is_one_smooth_tangent_section_and_is_read_in_every_genuine_angular_chart A g gs
 have localLaunch(i:C):∃U:Set C,IsOpen U ∧ i∈U ∧ ∃d>0,∃ψ:C×ℝ→C,
   ∀x∈U,ψ (x,0)=x ∧ IsMIntegralCurveOn (fun t=>ψ (x,t)) W (Ioo (-d) d) ∧
      ∀t∈Ioo (-d) d,ContMDiffAt (ModelWithCorners.prod PC RT) PC ∞ ψ (x,t):=by
   let c:=chartAt Y i
   let B:=ball (c i) (A i).d
   let v:=chargedNativePhysicalDriftVector (A i).A (g ∘ c.symm)
   have center:c i∈B:=mem_ball_self (A i).positive.2
   have tgt:B⊆c.target:=fun y hy=>(A i).sub ((A i).ball (ball_subset_closedBall hy))
   have back(y:Y)(hy:y∈c.target):ContMDiffAt PC PC ∞ c.symm y:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (c.open_target.mem_nhds hy)
   have front(x:C)(hx:x∈c.source):ContMDiffAt PC PC ∞ c x:=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (c.open_source.mem_nhds hx)
   have vf:ContDiffOn ℝ ∞ v B:=by
     intro y hy
     have gt:ContDiffAt ℝ ∞ (g ∘ c.symm) y:=contMDiffAt_iff_contDiffAt.mp ((gs _).comp y (back y (tgt hy)))
     exact ((the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A i) (g ∘ c.symm) y gt hy).2.1).contDiffWithinAt
   obtain ⟨V,vo,v0,d,dp,φ,body⟩:=a_smooth_native_vector_in_the_real_product_angle_plane_has_a_genuine_jointly_smooth_flow_on_a_whole_original_angle_neighborhood v B isOpen_ball (c i) center vf
   let U:=c.source∩c ⁻¹' V
   let ψ:=fun q:C×ℝ=>c.symm (φ (c q.1,q.2))
   refine ⟨U,c.isOpen_inter_preimage vo,⟨mem_chart_source _ i,v0⟩,d,dp,ψ,?_⟩
   intro x hx
   have xx:x∈c.source:=hx.1
   have vx:c x∈V:=hx.2
   obtain ⟨start,results⟩:=body (c x) vx
   refine ⟨by change c.symm (φ (c x,0))=x;rw [start,c.left_inv xx],?_,?_⟩
   · intro t ht
     let ρ:=fun s:ℝ=>φ (c x,s)
     let y:=ρ t;let z:=c.symm y
     obtain ⟨hy,_,der⟩:=results t ht
     have yt:y∈c.target:=tgt hy
     have zsrc:z∈c.source:=c.map_target yt
     have zy:c z=y:=c.right_inv yt
     have rb:mfderiv PC PC c z (W z)=v y:=by
       have hz:c z∈B:=zy.symm ▸ hy
       exact (read i z zsrc hz).trans (congrArg v zy)
     have md:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(c.symm:Y→C)) (f:=(c:C→Y)) z (by rw [zy];exact (back _ yt).mdifferentiableAt (by simp)) ((front _ zsrc).mdifferentiableAt (by simp)) (W z)
     have eq:(c.symm ∘ c)=ᶠ[𝓝 z] (@id C):=by filter_upwards [c.open_source.mem_nhds zsrc] with k hk;exact c.left_inv hk
     rw [eq.mfderiv_eq,mfderiv_id,rb,zy] at md
     have val:mfderiv PC PC c.symm y (v y)=W z:=md.symm
     have Dρ:HasMFDerivAt RT PC ρ t ((1:ℝ→L[ℝ]ℝ).smulRight (v y)):=hasMFDerivAt_iff_hasFDerivAt.mpr der.hasFDerivAt
     have comp:=((back y yt).mdifferentiableAt (by simp)).hasMFDerivAt.comp t Dρ
     have maps:(mfderiv PC PC c.symm y).comp ((1:ℝ→L[ℝ]ℝ).smulRight (v y))=(1:ℝ→L[ℝ]ℝ).smulRight (W z):=by
       apply ContinuousLinearMap.ext
       intro a
       change mfderiv PC PC c.symm y (a • v y)=a • W z
       rw [map_smul,val]
     change HasMFDerivWithinAt RT PC (c.symm ∘ ρ) (Ioo (-d) d) t ((1:ℝ→L[ℝ]ℝ).smulRight (W z))
     rw [←maps];exact comp.hasMFDerivWithinAt
   · intro t ht
     obtain ⟨hy,sm,_⟩:=results t ht
     let f:=fun z:C×ℝ=>(c z.1,z.2)
     have inner:ContMDiffAt (ModelWithCorners.prod PC RT) 𝓘(ℝ,Y×ℝ) ∞ f (x,t):=by
       apply (contMDiffAt_prod_module_iff f).2
       have fst:ContMDiffAt (ModelWithCorners.prod PC RT) PC ∞ (Prod.fst:C×ℝ→C) (x,t):=contMDiffAt_fst
       have snd:ContMDiffAt (ModelWithCorners.prod PC RT) RT ∞ (Prod.snd:C×ℝ→ℝ) (x,t):=contMDiffAt_snd
       exact ⟨ContMDiffAt.comp (g:=(c:C→Y)) (f:=(Prod.fst:C×ℝ→C)) (x,t) (front x xx) fst,snd⟩
     have localφ:ContMDiffAt 𝓘(ℝ,Y×ℝ) PC ∞ φ (f (x,t)):=contMDiffAt_iff_contDiffAt.mpr sm
     have cc:=ContMDiffAt.comp (f:=f) (g:=φ) (x,t) localφ inner
     exact ContMDiffAt.comp (f:=φ ∘ f) (g:=(c.symm:Y→C)) (x,t) (back _ (tgt hy)) cc
 obtain ⟨Φ,smo,start,curves,group⟩:=genuine_local_joint_angular_launches_of_one_smooth_vector_on_its_own_compact_label_have_one_unique_complete_jointly_smooth_all_time_action W (ws.of_le (by simp)) localLaunch
 exact ⟨W,Φ,read,smo,start,curves,group⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_raised_gaussian_drift_of_the_original_angular_density_has_a_complete_jointly_smooth_flow_with_the_same_velocity_in_all_physical_rooms
