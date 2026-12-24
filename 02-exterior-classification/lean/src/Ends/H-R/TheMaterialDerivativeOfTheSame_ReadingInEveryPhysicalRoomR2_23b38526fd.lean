import C30RSeatEndsTheActualCountedDegenerateHorizonDeterminesASingleRaisedPhysicalEinsteinMaxwellFluxInAllNativeAngularRoomsFromItsOneWeightedDensityR2
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]


/-- The material derivative is calculated on the actual material angle itself.
The density and its velocity are read in the very same angular Gaussian;
the scalar is smooth even where the velocity vanishes. -/
theorem one_native_positive_density_and_its_own_actual_material_drift_have_one_global_smooth_material_derivative_on_the_original_counted_angle
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ):
 let c:=fun i:C=>chartAt Y i
 let g:=fun i:C=>Γ ∘ (c i).symm
 let v:=fun i:C=>chargedNativePhysicalDriftVector (A i).A (g i)
 ∃u:C→ℝ,ContMDiff PC RModel ∞ u ∧
 ∀i y,y∈Metric.ball (c i i) (A i).d→u ((c i).symm y)=fderiv ℝ (g i) y (v i y):=by
 intro c g v
 let localWG:=fun (i:C)(y:Y)=>fderiv ℝ (g i) y (v i y)
 let u:=fun x:C=>localWG x (c x x)
 have tgt(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):y∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):ContDiffAt ℝ ∞ (g i) y:=by
   exact contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds (tgt i hy))))
 have localReg(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):ContDiffAt ℝ ∞ (localWG i) y:=
   ((reg i hy).fderiv_right (m:=∞) (by simp)).clm_apply (the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A i) _ _ (reg i hy) hy).2.1
 have eq(i x:C)(hm:x∈(c i).source)(hb:(c i) x∈Metric.ball (c i i) (A i).d):u x=localWG i ((c i) x):=by
   let e:=c x;let f:=c i;let z:=e x;let P:=chargedGaussianNativeAngularChange x i
   have hx:x∈e.source:=mem_chart_source _ _
   have y:e.symm z=x:=e.left_inv hx
   have si:e.symm z∈f.source:=by rw [y];exact hm
   have tar:z∈e.target:=e.map_source hx
   have hc:z∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
   have origin:P z=f x:=congrArg (fun a:C=>f a) y
   have hb':P z∈Metric.ball (f i) (A i).d:=by rw [origin];exact hb
   have trans:=the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane x i z tar si
   have read: g x=ᶠ[𝓝 z] (g i ∘ P):=by
     have es:ContinuousAt e.symm z:=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds tar)
     filter_upwards [es (f.open_source.mem_nhds si)] with b h
     exact congrArg Γ (f.left_inv h).symm
   have df: fderiv ℝ (g x) z=(fderiv ℝ (g i) (P z)).comp (fderiv ℝ P z):=(read.fderiv_eq (𝕜:=ℝ)).trans (((reg i hb').differentiableAt (by simp)).hasFDerivAt.comp z (trans.1.differentiableAt (by simp)).hasFDerivAt).fderiv
   have wv: (fderiv ℝ P z) (v x z)=v i (P z):=Filter.Eventually.self_of_nhds (x:=z) (p:=fun b:Y=>(fderiv ℝ P b) (v x b)=v i (P b)) (the_weighted_drift_one_form_its_raised_vector_and_its_norm_of_one_counted_degenerate_horizon_come_from_the_very_same_physical_angular_geometry_in_every_pair_of_its_actual_charts A Γ gs x i z hc si hb').2.1
   change fderiv ℝ (g x) z (v x z)=fderiv ℝ (g i) (f x) (v i (f x))
   rw [df,ContinuousLinearMap.comp_apply,wv,origin]
 refine ⟨u,?_,?_⟩
 · intro x
   have sx:x∈(c x).source:=mem_chart_source _ _
   have hx:(c x) x∈Metric.ball (c x x) (A x).d:=Metric.mem_ball_self (A x).positive.2
   have hc:ContMDiffAt PC PC ∞ (c x) x:=(contMDiffOn_chart (I:=PC) (n:=∞) (x:=x)).contMDiffAt ((c x).open_source.mem_nhds sx)
   have s:ContMDiffAt PC RModel ∞ (localWG x ∘ (c x)) x:=(contMDiffAt_iff_contDiffAt.mpr (localReg x hx)).comp x hc
   apply s.congr_of_eventuallyEq
   filter_upwards [(c x).open_source.mem_nhds sx,hc.continuousAt (Metric.isOpen_ball.mem_nhds hx)] with b h₁ h₂
   exact eq x b h₁ h₂
 · intro i y hy
   have hit:=tgt i hy
   have yy: c i ((c i).symm y)=y:=(c i).right_inv hit
   have bb:c i ((c i).symm y)∈Metric.ball (c i i) (A i).d:=by rw [yy];exact hy
   simpa only [yy] using eq i ((c i).symm y) ((c i).map_target hit) bb
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_native_positive_density_and_its_own_actual_material_drift_have_one_global_smooth_material_derivative_on_the_original_counted_angle
