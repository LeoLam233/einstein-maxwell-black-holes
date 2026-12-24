import C30RSeatEndsTheSameGenuineChargedGaussianAndOneScalarOnItsCountedAngularBodyProduceTheActualInvariantDriftAndItsNormInEveryOverlappingNativeRoomR2
open Set Function Filter Matrix
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "α" => (Y→L[ℝ]ℝ)
local notation "β" => (Y→L[ℝ]Y→L[ℝ]ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]

def chargedNativeScreenTwoForm : β:=
 (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)-
 (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

def chargedNativeActualFluxCovector {O:Set E}(A:ActualSmoothNHWrittenData O)(g:Y→ℝ)(x:Y):α:=
 let L:=chargedGaussianAngleInjection
 let W:=chargedNativePhysicalDriftOneForm A g
 let n:=chargedNativePhysicalDriftNorm A g
 let v:=chargedNativePhysicalDriftVector A g x
 let h:=chargedPhysicalDrift A (L x)
 let ψ:=A.ψ ∘ L
 let F:=A.ζ (L x) • chargedNativeScreenTwoForm
 fderiv ℝ n x+(fderiv ℝ W x v-(fderiv ℝ W x).flip v)+
 (h v-2*g x*A.ellV (L x)) • W x+
 (4*g x*ψ x) • (F v+g x • (fderiv ℝ ψ x-ψ x • h))

def chargedNativeActualFluxVector {O:Set E}(A:ActualSmoothNHWrittenData O)(g:Y→ℝ)(x:Y):Y:=
 chargedPhysicalPlaneSharp A (chargedGaussianAngleInjection x) (chargedNativeActualFluxCovector A g x)

private theorem actualAxisMem{H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}{i:C}
 (A:OriginalNativeChargedHorizonRoom H j i){y:Y}(hy:y∈Metric.ball (chartAt Y i i) A.d):
 chargedGaussianAngleInjection y∈originalChargedGaussianWrittenRoom A.δ A.O:=by
 have k:actualSingleNullCollarRead (chargedGaussianAngleInjection y)=(0,0,y):=by
   ext <;> simp [chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
 have d:=lt_of_lt_of_le A.positive.1 A.width
 rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,k]
 exact ⟨⟨neg_lt_zero.mpr d,d⟩,mem_univ _,A.ball (Metric.ball_subset_closedBall hy)⟩

theorem the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}{i:C}(A:OriginalNativeChargedHorizonRoom H j i)
 (g:Y→ℝ)(x:Y)(gx:ContDiffAt ℝ ∞ g x)(hx:x∈Metric.ball (chartAt Y i i) A.d):
 ContDiffAt ℝ ∞ (chargedNativePhysicalDriftOneForm A.A g) x ∧
 ContDiffAt ℝ ∞ (chargedNativePhysicalDriftVector A.A g) x ∧
 ContDiffAt ℝ ∞ (chargedNativePhysicalDriftNorm A.A g) x ∧ ContDiffAt ℝ ∞ (A.A.ψ ∘ chargedGaussianAngleInjection) x:=by
 let L:=chargedGaussianAngleInjection
 let W:=chargedNativePhysicalDriftOneForm A.A g
 let V:=chargedNativePhysicalDriftVector A.A g
 have mem:=actualAxisMem A hx
 have op:IsOpen (originalChargedGaussianWrittenRoom A.δ A.O):=
   (isOpen_Ioo.prod (isOpen_univ.prod A.op)).preimage actualSingleNullCollarRead.continuous
 have cs(f:E→ℝ)(h:ContDiffOn ℝ ∞ f (originalChargedGaussianWrittenRoom A.δ A.O)):ContDiffAt ℝ ∞ (f ∘ L) x:=
   (h.contDiffAt (op.mem_nhds mem)).comp x L.contDiff.contDiffAt
 have h₁:=cs A.A.h₁ A.A.h₁C;have h₂:=cs A.A.h₂ A.A.h₂C
 have dw:ContDiffAt ℝ ∞ W x:=(gx.fderiv_right (m:=∞) (by simp)).add (gx.smul ((h₁.smul contDiffAt_const).add (h₂.smul contDiffAt_const)))
 have p:=cs A.A.a A.A.aC;have q:=cs A.A.b A.A.bC;have s:=cs A.A.c A.A.cC
 have det:=((p.mul s).sub (q.pow 2))
 have nz:gncScreenDet (A.A.a (L x)) (A.A.b (L x)) (A.A.c (L x))≠0:=(A.A.positive (L x) mem).ne'
 have w₀:ContDiffAt ℝ ∞ (fun z=>W z ((1,0):Y)) x:=dw.clm_apply contDiffAt_const
 have w₁:ContDiffAt ℝ ∞ (fun z=>W z ((0,1):Y)) x:=dw.clm_apply contDiffAt_const
 have v:ContDiffAt ℝ ∞ V x:=(((s.mul w₀).sub (q.mul w₁)).div det nz).prodMk (((p.mul w₁).sub (q.mul w₀)).div det nz)
 exact ⟨dw,v,dw.clm_apply v,cs _ A.A.ψC⟩

/-- This is twice the density-free physical flux.  No matching of fluxes,
Christoffel symbols, derivatives of the emf or sign of an angular chart
is assumed. Both original tensors are taken on the same Gaussian axis. -/
theorem the_actual_charged_flux_and_its_raised_vector_in_two_original_horizon_rooms_are_readings_of_the_same_angular_current
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(smooth:ContMDiff PC RModel ∞ Γ)(i k:C)(x:Y)
 (hi:x∈Metric.ball (chartAt Y i i) (A i).d)
 (sk:(chartAt Y i).symm x∈(chartAt Y k).source)
 (hk:chargedGaussianNativeAngularChange i k x∈Metric.ball (chartAt Y k k) (A k).d):
 let g:=fun l:C=>Γ ∘ (chartAt Y l).symm
 let P:=chargedGaussianNativeAngularChange i k
 let J:=fderiv ℝ P x
 chargedNativeActualFluxCovector (A i).A (g i) x=(chargedNativeActualFluxCovector (A k).A (g k) (P x)).comp J ∧
 J (chargedNativeActualFluxVector (A i).A (g i) x)=chargedNativeActualFluxVector (A k).A (g k) (P x):=by
 intro g P J
 let e:=chartAt Y i;let f:=chartAt Y k;let L:=chargedGaussianAngleInjection
 let n:=fun l:C=>chargedNativePhysicalDriftNorm (A l).A (g l)
 let W:=fun l:C=>chargedNativePhysicalDriftOneForm (A l).A (g l)
 let v:=fun l:C=>chargedNativePhysicalDriftVector (A l).A (g l)
 let h:=fun (l:C)(z:Y)=>chargedPhysicalDrift (A l).A (L z)
 let ψ:=fun l:C=>(A l).A.ψ ∘ L
 let ell:=fun l:C=>(A l).A.ellV ∘ L
 let F:=fun (l:C)(z:Y)=>(A l).A.ζ (L z) • chargedNativeScreenTwoForm
 have tgt(l:C)(z:Y)(hz:z∈Metric.ball (chartAt Y l l) (A l).d):z∈(chartAt Y l).target:=(A l).sub ((A l).ball (Metric.ball_subset_closedBall hz))
 have sc:ContDiffAt ℝ ∞ (g k) (P x):=contMDiffAt_iff_contDiffAt.mp ((smooth _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=k)).contMDiffAt (f.open_target.mem_nhds (tgt k _ hk))))
 have reg:=the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A k) (g k) (P x) sc hk
 have trans:=the_original_gaussian_angular_transition_is_smooth_and_its_derivative_covers_the_full_target_tangent_plane i k x (tgt i _ hi) sk
 have wv:=the_weighted_drift_one_form_its_raised_vector_and_its_norm_of_one_counted_degenerate_horizon_come_from_the_very_same_physical_angular_geometry_in_every_pair_of_its_actual_charts A Γ smooth i k x hi sk hk
 have fields(y:Y)(u:y∈Metric.ball (e i) (A i).d)(s:e.symm y∈f.source)(z:P y∈Metric.ball (f k) (A k).d):=
   the_eight_original_charged_end_fields_are_an_actual_metric_one_form_two_scalars_and_one_area_form_in_all_the_same_physical_angular_charts_including_the_horizon_itself A i k y u s z
 have core:=fields x hi sk hk
 simp only [chargedTrueAngularAxisPoint,zero_smul,zero_add] at core
 have es:ContinuousAt e.symm x:=e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (tgt i _ hi))
 have ψread:ψ i=ᶠ[𝓝 x](ψ k ∘ P):=by
   filter_upwards [Metric.isOpen_ball.mem_nhds hi,es (f.open_source.mem_nhds sk),trans.1.continuousAt (Metric.isOpen_ball.mem_nhds hk)] with z u v w
   change (A i).A.ψ (chargedGaussianAngleInjection z)=(A k).A.ψ (chargedGaussianAngleInjection (chargedGaussianNativeAngularChange i k z))
   simpa only [chargedTrueAngularAxisPoint,zero_smul,zero_add] using (fields z u v w).1.2
 have gread:g i x=g k (P x):=congrArg Γ (f.left_inv sk).symm
 have fld(p q:Y):F i x p q=F k (P x) (J p) (J q):=by
   change (A i).A.ζ (L x)*chargedTrueScreenArea p q=(A k).A.ζ (L (P x))*chargedTrueScreenArea (J p) (J q)
   exact core.2.2.2 p q
 have m(q:Y):chargedNativeActualFluxCovector (A i).A (g i) x q=chargedNativeActualFluxCovector (A k).A (g k) (P x) (J q):=by
   exact the_true_charged_horizon_flux_covector_is_natural_under_the_original_angular_coordinate_change P x trans.1
     (g i) (g k) (n i) (n k) (ψ i) (ψ k) (ell i) (ell k) (W i) (W k) (h i) (h k) (F i) (F k) (v i) (v k)
     (reg.2.2.1.differentiableAt (by simp)) (reg.2.2.2.differentiableAt (by simp)) (reg.1.differentiableAt (by simp)) wv.2.2 ψread wv.1 gread core.1.1 core.2.1 fld (Filter.Eventually.self_of_nhds (x:=x) (p:=fun z:Y=>fderiv ℝ P z (v i z)=v k (P z)) wv.2.1) q
 refine ⟨ContinuousLinearMap.ext m,?_⟩
 apply (the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen (A k).A (L (P x)) (actualAxisMem _ hk) _ _).1
 intro u
 obtain ⟨p,hp⟩:=trans.2 u
 change J p=u at hp
 rw [←hp]
 exact (core.2.2.1 _ p).symm.trans (((the_true_native_angular_dual_is_the_unique_vector_paired_with_the_material_covector_on_its_own_screen (A i).A (L x) (actualAxisMem _ hi) _ _).2 rfl p).trans (m p))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell
#print axioms EMClassification.C30RSeatEnds.the_actual_charged_flux_and_its_raised_vector_in_two_original_horizon_rooms_are_readings_of_the_same_angular_current
