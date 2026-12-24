import C30RSeatEndsAllEightNativeChargedScreenCoefficientsOfTheActualCountedDegenerateHorizonHaveTheirOwnAngularTensorLawsAtTheZeroSectionOfThatSameSpacetimeGaussianR4
import C30RSeatEndsTheActualChargedAngularMetricAndTheOneDensityGradientDetermineTheirSingleIntrinsicDriftVectorAndItsNormOnEveryPhysicalGaussianOverlap
open Set Function Filter Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.ClassificationInput
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "α" => (Y→L[ℝ]ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

def chargedNativePhysicalDriftOneForm {O:Set E}(A:ActualSmoothNHWrittenData O)(γ:Y→ℝ)(y:Y):α:=
 fderiv ℝ γ y+γ y • chargedPhysicalDrift A (chargedGaussianAngleInjection y)
def chargedNativePhysicalDriftVector {O:Set E}(A:ActualSmoothNHWrittenData O)(γ:Y→ℝ)(y:Y):Y:=
 chargedPhysicalPlaneSharp A (chargedGaussianAngleInjection y) (chargedNativePhysicalDriftOneForm A γ y)
def chargedNativePhysicalDriftNorm {O:Set E}(A:ActualSmoothNHWrittenData O)(γ:Y→ℝ)(y:Y):ℝ:=
 chargedNativePhysicalDriftOneForm A γ y (chargedNativePhysicalDriftVector A γ y)

/-- The two-way change of coordinates is the actual old chart change on
the separated angular manifold. Its differential is surjective, including
at points with a nontrivial drift, because its real inverse has the chain rule. -/
theorem the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane
 (i k:C)(y:Y)(ht:y∈(chartAt Y i).target)(hs:(chartAt Y i).symm y∈(chartAt Y k).source):
 ContDiffAt ℝ ∞ (chargedGaussianNativeAngularChange i k) y ∧
 Surjective (fderiv ℝ (chargedGaussianNativeAngularChange i k) y):=by
 let e:=chartAt Y i;let f:=chartAt Y k
 let P:=chargedGaussianNativeAngularChange i k
 let Q:=chargedGaussianNativeAngularChange k i
 have sc(j l:C)(x:Y)(h:x∈(chartAt Y j).target)(u:(chartAt Y j).symm x∈(chartAt Y l).source):
      ContDiffAt ℝ ∞ (chargedGaussianNativeAngularChange j l) x:=
   contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I:=PC) (x:=l)).contMDiffAt ((chartAt Y l).open_source.mem_nhds u)).comp x ((contMDiffOn_chart_symm (I:=PC) (x:=j)).contMDiffAt ((chartAt Y j).open_target.mem_nhds h)))
 have p:ContDiffAt ℝ ∞ P y:=sc i k y ht hs
 have pt:P y∈f.target:=f.map_source hs
 have ft:f.symm (P y)=e.symm y:=f.left_inv hs
 have inc:f.symm (P y)∈e.source:=ft ▸ e.map_target ht
 have q:ContDiffAt ℝ ∞ Q (P y):=sc k i _ pt inc
 have qp:Q (P y)=y:=by change e (f.symm (P y))=y;rw [ft,e.right_inv ht]
 have dc:ContinuousAt f.symm (P y):=f.continuousOn_symm.continuousAt (f.open_target.mem_nhds pt)
 have agree:P ∘ Q=ᶠ[𝓝 (P y)] id:=by
   filter_upwards [f.open_target.mem_nhds pt,dc (e.open_source.mem_nhds inc)] with v hv hw
   change f (e.symm (e (f.symm v)))=v
   rw [e.left_inv hw,f.right_inv hv]
 have h:=agree.fderiv_eq (𝕜:=ℝ)
 have dp:DifferentiableAt ℝ P (Q (P y)):=by rw [qp];exact p.differentiableAt (by simp)
 rw [fderiv_comp (P y) dp (q.differentiableAt (by simp)),qp,fderiv_id] at h
 refine ⟨p,fun u=>⟨fderiv ℝ Q (P y) u,?_⟩⟩
 exact DFunLike.congr_fun h u

/-- The real scalar is read using the actual physical label. The three
overlap laws are conclusions from the four-dimensional original g/F
limit and the counted Gaussian, not extra tensor data of a model. -/
theorem the_weighted_drift_one_form_its_raised_vector_and_its_norm_of_one_counted_degenerate_horizon_come_from_the_very_same_physical_angular_geometry_in_every_pair_of_its_actual_charts
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(i k:C)(y:Y)
 (hi:y∈Metric.ball (chartAt Y i i) (A i).d)
 (sk:(chartAt Y i).symm y∈(chartAt Y k).source)
 (hk:chargedGaussianNativeAngularChange i k y∈Metric.ball (chartAt Y k k) (A k).d):
 let g:=fun l:C=>Γ ∘ (chartAt Y l).symm
 let W:=fun l:C=>chargedNativePhysicalDriftOneForm (A l).A (g l)
 let v:=fun l:C=>chargedNativePhysicalDriftVector (A l).A (g l)
 let n:=fun l:C=>chargedNativePhysicalDriftNorm (A l).A (g l)
 let P:=chargedGaussianNativeAngularChange i k
 W i=ᶠ[𝓝 y](fun z=>(W k (P z)).comp (fderiv ℝ P z)) ∧
 (∀ᶠz in 𝓝 y,fderiv ℝ P z (v i z)=v k (P z)) ∧ n i=ᶠ[𝓝 y](n k ∘ P):=by
 intro g W v n P
 let e:=chartAt Y i;let f:=chartAt Y k
 have target(l:C)(q:Y)(mem:q∈Metric.ball (chartAt Y l l) (A l).d):q∈(chartAt Y l).target:=
   (A l).sub ((A l).ball (Metric.ball_subset_closedBall mem))
 have room(l:C)(q:Y)(mem:q∈Metric.ball (chartAt Y l l) (A l).d):
   chargedGaussianAngleInjection q∈originalChargedGaussianWrittenRoom (A l).δ (A l).O:=by
   have k:actualSingleNullCollarRead (chargedGaussianAngleInjection q)=(0,0,q):=by
     ext <;> simp [chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   have dp:=lt_of_lt_of_le (A l).positive.1 (A l).width
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,k]
   exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,(A l).ball (Metric.ball_subset_closedBall mem)⟩
 have core(x:Y)(h:x∈Metric.ball (e i) (A i).d)(u:e.symm x∈f.source)(h':P x∈Metric.ball (f k) (A k).d):
   W i x=(W k (P x)).comp (fderiv ℝ P x) ∧ fderiv ℝ P x (v i x)=v k (P x) ∧ n i x=n k (P x):=by
   have ps:=the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane i k x (target i _ h) u
   have dc:ContinuousAt e.symm x:=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (target i x h))
   have agree:g i=ᶠ[𝓝 x](g k ∘ P):=by
     filter_upwards [dc (f.open_source.mem_nhds u)] with z hz
     change Γ (e.symm z)=Γ (f.symm (f (e.symm z)))
     rw [f.left_inv hz]
   have dΓ:ContDiffAt ℝ ∞ (g k) (P x):=contMDiffAt_iff_contDiffAt.mp
      ((gs _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (f.open_target.mem_nhds (target k _ h'))))
   have laws:=the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A i k x h u h'
   simp only [chargedTrueAngularAxisPoint,zero_smul,zero_add] at laws
   exact the_original_positive_density_and_the_true_Gaussian_angular_metric_define_the_same_material_weighted_drift_and_norm_in_two_coordinate_readings
     (A i).A (A k).A _ _ (room i x h) (room k _ h') P x (ps.1.differentiableAt (by simp)) ps.2 (g i) (g k) agree (dΓ.differentiableAt (by simp)) laws.2.1 laws.2.2.1
 have s₁:ContinuousAt e.symm y:=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (target i y hi))
 have ps:ContinuousAt P y:=(the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane i k y (target i _ hi) sk).1.continuousAt
 have all:∀ᶠz in 𝓝 y,W i z=(W k (P z)).comp (fderiv ℝ P z) ∧ fderiv ℝ P z (v i z)=v k (P z) ∧ n i z=n k (P z):=by
   filter_upwards [Metric.isOpen_ball.mem_nhds hi,s₁ (f.open_source.mem_nhds sk),ps (Metric.isOpen_ball.mem_nhds hk)] with z h u h'
   exact core z h u h'
 exact ⟨all.mono (fun _ h=>h.1),all.mono (fun _ h=>h.2.1),all.mono (fun _ h=>h.2.2)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_weighted_drift_one_form_its_raised_vector_and_its_norm_of_one_counted_degenerate_horizon_come_from_the_very_same_physical_angular_geometry_in_every_pair_of_its_actual_charts
