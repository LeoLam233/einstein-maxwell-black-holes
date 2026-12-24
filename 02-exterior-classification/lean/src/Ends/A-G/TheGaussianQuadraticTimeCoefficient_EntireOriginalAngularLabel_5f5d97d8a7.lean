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

def actualNativeHorizonWrittenBalance {U:Set E}(A:ActualSmoothNHWrittenData U)(g:Y→ℝ)(y:Y):ℝ:=
 g y*A.ellV (chargedGaussianAngleInjection y)-chargedNativePhysicalDriftNorm A g y/g y

/-- This scalar is identified on the original angular overlaps by the actual
Einstein--Maxwell fields and by the genuine metric norm, without assuming
a sign or any constancy of the quadratic lapse. -/
theorem the_original_quadratic_Gaussian_coefficient_and_the_norm_of_its_own_charged_material_drift_define_one_smooth_intrinsic_balance_scalar_on_the_entire_physical_angular_component
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x):
 let c:=fun i:C=>chartAt Y i;let g:=fun i:C=>Γ ∘ (c i).symm
 ∃Z:C→ℝ,ContMDiff PC RModel ∞ Z ∧ ∀i y,y∈Metric.ball (c i i) (A i).d→
 Z ((c i).symm y)=actualNativeHorizonWrittenBalance (A i).A (g i) y:=by
 intro c g
 let v:=fun i:C=>actualNativeHorizonWrittenBalance (A i).A (g i)
 let Z:=fun x:C=>v x (c x x)
 let L:=chargedGaussianAngleInjection
 have tgt(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):y∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have reg(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):ContDiffAt ℝ ∞ (g i) y:=
   contMDiffAt_iff_contDiffAt.mp ((gs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds (tgt i hy))))
 have localReg(i:C){y:Y}(hy:y∈Metric.ball (c i i) (A i).d):ContDiffAt ℝ ∞ (v i) y:=by
   have amem:L y∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
     have kk:actualSingleNullCollarRead (L y)=(0,0,y):=by ext <;>simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
     have pos:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
     rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,kk]
     exact ⟨⟨neg_lt_zero.mpr pos,pos⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall hy)⟩
   have op:IsOpen (originalChargedGaussianWrittenRoom (A i).δ (A i).O):=(isOpen_Ioo.prod (isOpen_univ.prod (A i).op)).preimage actualSingleNullCollarRead.continuous
   have ell:ContDiffAt ℝ ∞ (fun t:Y=>(A i).A.ellV (L t)) y:=((A i).A.ellC.contDiffAt (op.mem_nhds amem)).comp y L.contDiff.contDiffAt
   have nn:=(the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A i) _ _ (reg i hy) hy).2.2.1
   exact ((reg i hy).mul ell).sub (nn.div (reg i hy) (gp _).ne')
 have eq(i x:C)(hm:x∈(c i).source)(hb:(c i) x∈Metric.ball (c i i) (A i).d):Z x=v i ((c i) x):=by
   let e:=c x;let f:=c i;let z:=e x;let P:=chargedGaussianNativeAngularChange x i
   have hx:x∈e.source:=mem_chart_source _ _
   have hit:e.symm z=x:=e.left_inv hx
   have si:e.symm z∈f.source:=by rw [hit];exact hm
   have hc:z∈Metric.ball (e x) (A x).d:=Metric.mem_ball_self (A x).positive.2
   have origin:P z=f x:=congrArg (fun a:C=>f a) hit
   have hb':P z∈Metric.ball (f i) (A i).d:=by rw [origin];exact hb
   have field:=(the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A x i z hc si hb').1.1
   simp only [chargedTrueAngularAxisPoint,zero_smul,zero_add] at field
   change (A x).A.ellV (L z)=(A i).A.ellV (L (P z)) at field
   have norm: chargedNativePhysicalDriftNorm (A x).A (g x) z=chargedNativePhysicalDriftNorm (A i).A (g i) (P z):=
     (the_weighted_drift_one_form_its_raised_vector_and_its_norm_of_one_counted_degenerate_horizon_come_from_the_very_same_physical_angular_geometry_in_every_pair_of_its_actual_charts A Γ gs x i z hc si hb').2.2.eq_of_nhds
   have same:g x z=g i (f x):=by change Γ (e.symm z)=Γ (f.symm (f x));rw [hit,f.left_inv hm]
   change g x z*(A x).A.ellV (L z)-chargedNativePhysicalDriftNorm (A x).A (g x) z/g x z=g i (f x)*(A i).A.ellV (L (f x))-chargedNativePhysicalDriftNorm (A i).A (g i) (f x)/g i (f x)
   rw [same,field,norm,origin]
 refine ⟨Z,?_,?_⟩
 · intro x
   have sx:x∈(c x).source:=mem_chart_source _ _
   have hx:(c x) x∈Metric.ball (c x x) (A x).d:=Metric.mem_ball_self (A x).positive.2
   have hc:ContMDiffAt PC PC ∞ (c x) x:=(contMDiffOn_chart (I:=PC) (n:=∞) (x:=x)).contMDiffAt ((c x).open_source.mem_nhds sx)
   have s:ContMDiffAt PC RModel ∞ (v x ∘ (c x)) x:=(contMDiffAt_iff_contDiffAt.mpr (localReg x hx)).comp x hc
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
#print axioms EMClassification.C30RSeatEnds.the_original_quadratic_Gaussian_coefficient_and_the_norm_of_its_own_charged_material_drift_define_one_smooth_intrinsic_balance_scalar_on_the_entire_physical_angular_component
