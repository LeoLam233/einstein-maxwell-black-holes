import TOD2_FORWARD_KN_ACTUAL_EVERY_NATIVE_SECTION_CHART_OF_THE_ORIGINAL_SMOOTH_GRAPH_HAS_A_REAL_SMOOTH_CLOCK_AND_ITS_TRUE_FOUR_DIFFERENTIALS_AT_EVERY_POINT_NOT_ONLY_THE_CHART_CENTER_M81
import integration_tod3.RecoveryActualOriginalTimeNormalizationBeforeAnyStaticDevelopment
import TOD4_ORIGINAL_KOMAR_DUAL_STATIONARITY_R4

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_for_every_true_stationary_time_translation_of_the_original_DOC_the_covector_of_the_normalized_clock_of_the_same_section_pulls_back_to_itself_on_every_physical_tangent
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (x:H.actualOutsideOpen) (t:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let clk:=actualRecoveryOriginalSectionClock H D σ
    let φ:=H.flow.eval t
    ContMDiff CutModel STModel ∞ σ →
      ∀v:TVec x.val,mfderiv STModel RModel clk (φ x.val) (mfderiv STModel STModel φ x.val v)=mfderiv STModel RModel clk x.val v:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro clk φ ss v
  obtain ⟨z,zz,_,_⟩:=actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit H D σ x t
  let shift:=fun b:ℝ=>b+D.a*t
  have germ:clk∘φ=ᶠ[𝓝 x.val]shift∘clk:=by
    filter_upwards [H.actualOutside_isOpen.mem_nhds x.property] with p hp
    obtain ⟨u,eu,_,value⟩:=actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit H D σ ⟨p,hp⟩ t
    change clk (H.flow.eval t p)=clk p+D.a*t
    rw [←eu];exact value
  have dc(w:H.actualOutsideOpen):MDifferentiableAt STModel RModel clk w.val:=
    (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H D σ ss w).mdifferentiableAt (by simp)
  have dφ:MDifferentiableAt STModel STModel φ x.val:=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have dsh:HasFDerivAt shift (ContinuousLinearMap.id ℝ ℝ) (clk x.val):=(hasFDerivAt_id (clk x.val)).add_const (D.a*t)
  have eq:=germ.mfderiv_eq (I:=STModel) (I':=RModel)
  have dcz:MDifferentiableAt STModel RModel clk (φ x.val):=by
    change MDifferentiableAt STModel RModel clk (H.flow.eval t x.val)
    rw [←zz];exact dc z
  rw [mfderiv_comp x.val dcz dφ,mfderiv_comp x.val dsh.differentiableAt.mdifferentiableAt (dc x),mfderiv_eq_fderiv,dsh.fderiv] at eq
  exact congrArg (fun L:TVec x.val→L[ℝ]ℝ=>L v) eq
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_for_every_true_stationary_time_translation_of_the_original_DOC_the_covector_of_the_normalized_clock_of_the_same_section_pulls_back_to_itself_on_every_physical_tangent

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_any_physical_two_tensor_on_the_original_stationary_DOC_with_a_short_pullback_identity_on_its_true_columns_at_every_event_has_the_full_stationary_law_for_arbitrary_original_time
    (H:ClassificationInput (M:=M) (S:=S)) (B:MetricField M)
    (short:∀(x:M),x∈H.outside→∀u v:TVec x,
      (fun t:ℝ=>B (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v))=ᶠ[𝓝 0](fun _=>B x u v)):
    ∀(t:ℝ)(x:M),x∈H.outside→∀u v:TVec x,
      B (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=B x u v:=by
  intro t x hx u v
  let L:=fun t:ℝ=>mfderiv STModel STModel (H.flow.eval t) x
  let f:=fun s:ℝ=>B (H.flow.eval s x) (L s u) (L s v)
  have comp(a b:ℝ):H.flow.eval (a+b)=H.flow.eval a ∘ H.flow.eval b:=funext (fun y=>H.flow.add a b y)
  have jet(a b:ℝ):L (a+b)=(mfderiv STModel STModel (H.flow.eval a) (H.flow.eval b x)).comp (L b):=by
    change mfderiv STModel STModel (H.flow.eval (a+b)) x=_
    rw [comp]
    exact mfderiv_comp x ((H.metric_stationary a).1.contMDiffAt.mdifferentiableAt (by simp)) ((H.metric_stationary b).1.contMDiffAt.mdifferentiableAt (by simp))
  have germ(a:ℝ):f=ᶠ[𝓝 a](fun _=>f a):=by
    have limit:Tendsto (fun b:ℝ=>b-a) (𝓝 a) (𝓝 0):=by
      have h:ContinuousAt (fun b:ℝ=>b-a) a:=continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using h.tendsto
    have near:=(short (H.flow.eval a x) (H.outside_stationary a hx) (L a u) (L a v)).comp_tendsto limit
    filter_upwards [near] with b hb
    calc
      f b=f ((b-a)+a):=congrArg f (sub_add_cancel b a).symm
      _=f a:=by
        change B (H.flow.eval ((b-a)+a) x) (L ((b-a)+a) u) (L ((b-a)+a) v)=_
        rw [jet,H.flow.add]
        exact hb
  have d(a:ℝ):HasDerivAt f 0 a:=(hasDerivAt_const a (f a)).congr_of_eventuallyEq (germ a)
  have fixed:f t=f 0:=isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ (fun a _=>(d a).differentiableAt.differentiableWithinAt) (fun a _=>(d a).deriv) (mem_univ t) (mem_univ 0)
  have ident:H.flow.eval 0=id:=funext H.flow.zero
  have zerof:f 0=B x u v:=by
    change B (H.flow.eval 0 x) (mfderiv STModel STModel (H.flow.eval 0) x u) (mfderiv STModel STModel (H.flow.eval 0) x v)=_
    rw [ident,mfderiv_id]; rfl
  exact fixed.trans zerof
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_any_physical_two_tensor_on_the_original_stationary_DOC_with_a_short_pullback_identity_on_its_true_columns_at_every_event_has_the_full_stationary_law_for_arbitrary_original_time

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem kn_actual_the_read_of_any_original_two_tensor_after_the_real_stationary_map_in_one_chart_is_the_original_tensor_on_the_two_genuine_manifold_tangent_pushforwards_with_no_invariance_premise
    (φ:StationaryFlow M) (F:MetricField M) (p:M) (t:ℝ) (x u v:E)
    (hx:x∈(extChartAt STModel p).target)
    (ht:φ.eval t ((extChartAt STModel p).symm x)∈(extChartAt STModel p).source)
    (hs:MDifferentiableAt STModel STModel (φ.eval t) ((extChartAt STModel p).symm x)):
    let q:=chartWrittenFlow φ p (t,x)
    let J:=fderiv ℝ (fun y:E=>chartWrittenFlow φ p (t,y)) x
    let a:=(extChartAt STModel p).symm x
    let L:=mfderiv STModel STModel (φ.eval t) a
    let A:=mfderiv STModel STModel (extChartAt STModel p).symm x
    chartB (coordTensor F p) q (J u) (J v)=F (φ.eval t a) (L (A u)) (L (A v)) := by
  let e := extChartAt STModel p
  let y := e.symm x
  let s := φ.eval t y
  let q := e s
  let W := fun z : SpaceTimeModel => e (φ.eval t (e.symm z))
  let J := fderiv ℝ W x
  let D := mfderiv STModel STModel (φ.eval t) y
  let Ecol := mfderiv STModel STModel e.symm x
  change chartB (coordTensor F p) q (J u) (J v) = F s (D (Ecol u)) (D (Ecol v))
  have hφ : MDifferentiableAt STModel STModel (φ.eval t) y :=
    hs
  have hts : φ.eval t y ∈ (chartAt SpaceTimeModel p).source := by
    simpa only [y,e,extChartAt_source] using ht
  have hJ (w : SpaceTimeModel) :
      J w = mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e s (D (Ecol w)) := by
    have hh := writtenChart_actual_chain (φ.eval t) p p x w hx hφ hts
    change (mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) W x w : SpaceTimeModel) =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e s (D (Ecol w)) at hh
    rwa [mfderiv_eq_fderiv] at hh
  have hphys (w : SpaceTimeModel) :
      mfderiv STModel STModel e.symm q (J w) = D (Ecol w) := by
    rw [hJ w]
    exact physicalTangent_chart_right_inverse_at_source p s ht (D (Ecol w))
  have hq : e.symm q = s := e.left_inv ht
  rw [chartB_physical]
  change F (e.symm q) (mfderiv STModel STModel e.symm q (J u)) (mfderiv STModel STModel e.symm q (J v))=F s (D (Ecol u)) (D (Ecol v))
  rw [hphys u,hphys v,hq]
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_read_of_any_original_two_tensor_after_the_real_stationary_map_in_one_chart_is_the_original_tensor_on_the_two_genuine_manifold_tangent_pushforwards_with_no_invariance_premise

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_genuine_oriented_Hodge_of_any_original_DOC_stationary_tensor_with_the_physical_stationary_metric_has_its_own_stationary_pullback_germ_without_assuming_its_dual_is_stationary
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (A:MetricField M) (stat:∀(t:ℝ)(z:M),z∈H.outside→∀u v:TVec z,
      A (H.flow.eval t z) (mfderiv STModel STModel (H.flow.eval t) z u) (mfderiv STModel STModel (H.flow.eval t) z v)=A z u v)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hD : (extChartAt STModel p).symm x ∈ H.outside) (i j : Ix4) :
    let B := coordTensor (actualOrientedDual o H.g A) p
    (fun t : ℝ =>
      let G := chartWrittenFlow H.flow p
      let L := fderiv ℝ (fun y : SpaceTimeModel => G (t,y)) x
      chartB B (G (t,x)) (L (eAxis i)) (L (eAxis j))) =ᶠ[𝓝 (0:ℝ)]
        fun _ => chartB B x (eAxis i) (eAxis j) := by
  let e:=extChartAt STModel p
  let z:=e.symm x
  have live:ContinuousAt (fun t:ℝ=>H.flow.eval t z) 0:=(H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have mem:H.flow.eval 0 z∈e.source:=by rw [H.flow.zero];exact e.map_target hx
  apply actualDual_inherits_local_matrix_pull H o A p x hx hD _ i j
  filter_upwards [live.eventually ((isOpen_extChartAt_source p).mem_nhds mem)] with t ht
  let P:=chartWrittenFlow H.flow p
  let L:=fderiv ℝ (fun y:E=>P (t,y)) x
  let J:=fluxTransferMatrix L
  change coordTensor A p x=J.transpose*coordTensor A p (P (t,x))*J
  ext a b
  rw [fluxTransferMatrix_pair,←chartB_axes (coordTensor A p) x a b]
  have k:=kn_actual_the_read_of_any_original_two_tensor_after_the_real_stationary_map_in_one_chart_is_the_original_tensor_on_the_two_genuine_manifold_tangent_pushforwards_with_no_invariance_premise H.flow A p t x (eAxis a) (eAxis b) hx ht ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
  let I:=mfderiv STModel STModel e.symm x
  have same:=stat t z hD (I (eAxis a)) (I (eAxis b))
  exact (chartB_physical A p x (eAxis a) (eAxis b)).trans (same.symm.trans k.symm)
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_oriented_Hodge_of_any_original_DOC_stationary_tensor_with_the_physical_stationary_metric_has_its_own_stationary_pullback_germ_without_assuming_its_dual_is_stationary

namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
theorem kn_actual_the_original_stationary_flow_preserves_the_genuine_oriented_spacetime_Hodge_dual_of_every_source_two_tensor_invariant_on_the_actual_DOC_at_all_real_times_and_on_all_physical_tangents
    (H:ClassificationInput (M:=M) (S:=S)) (o:ActualOrientationOn H.outside) (A:MetricField M)
    (inv:∀(t:ℝ)(x:M),x∈H.outside→∀u v:TVec x,
      A (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=A x u v):
    let B:=actualOrientedDual o H.g A
    ∀(t:ℝ)(x:M),x∈H.outside→∀u v:TVec x,
      B (H.flow.eval t x) (mfderiv STModel STModel (H.flow.eval t) x u) (mfderiv STModel STModel (H.flow.eval t) x v)=B x u v:=by
  intro B
  apply kn_actual_any_physical_two_tensor_on_the_original_stationary_DOC_with_a_short_pullback_identity_on_its_true_columns_at_every_event_has_the_full_stationary_law_for_arbitrary_original_time H B
  intro x hx u v
  let e:=extChartAt STModel x
  let y:=e x
  let z:=e.symm y
  have sx:x∈e.source:=mem_extChartAt_source _
  have yx:y∈e.target:=e.map_source sx
  have zx:z=x:=e.left_inv sx
  have zd:z∈H.outside:=zx.symm ▸ hx
  let q:=fun t:ℝ=>chartWrittenFlow H.flow x (t,y)
  let J:=fun t:ℝ=>fderiv ℝ (fun w:E=>chartWrittenFlow H.flow x (t,w)) y
  let g:=coordTensor B x
  let L:=mfderiv STModel STModel e.symm y
  let D:=fun t:ℝ=>mfderiv STModel STModel (H.flow.eval t) z
  have cyl:∀ᶠ t:ℝ in 𝓝 0,∀i j:Ix4,chartB g (q t) (J t (eAxis i)) (J t (eAxis j))=chartB g y (eAxis i) (eAxis j):=
    Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (fun j=>
       kn_actual_the_genuine_oriented_Hodge_of_any_original_DOC_stationary_tensor_with_the_physical_stationary_metric_has_its_own_stationary_pullback_germ_without_assuming_its_dual_is_stationary H o A inv x y yx zd i j))
  have ct:ContinuousAt (fun t:ℝ=>H.flow.eval t z) 0:=(H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have zs:H.flow.eval 0 z∈e.source:=by rw [H.flow.zero,zx];exact sx
  filter_upwards [cyl,ct.eventually ((isOpen_extChartAt_source x).mem_nhds zs)] with t ht hs
  have slots(i j:Ix4):
      B (H.flow.eval t z) (D t (L (eAxis i))) (D t (L (eAxis j)))=B z (L (eAxis i)) (L (eAxis j)):=by
    have a:=kn_actual_the_read_of_any_original_two_tensor_after_the_real_stationary_map_in_one_chart_is_the_original_tensor_on_the_two_genuine_manifold_tangent_pushforwards_with_no_invariance_premise H.flow B x t y (eAxis i) (eAxis j) yx hs ((H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp))
    exact a.symm.trans ((ht i j).trans (chartB_physical B x y _ _))
  -- Apply the scalar-basis argument in the native model E twice.  Expanding
  -- a sum under a map between two different manifold tangent fibres directly
  -- can leave `map_sum` elaborated at the wrong additive instance.
  let P₁:E→L[ℝ]E:=(D t).comp L
  let P₀:E→L[ℝ]E:=L
  let B₁:ChartBilinear:=B (H.flow.eval t z)
  let B₀:ChartBilinear:=B z
  have fixed (f g:E→L[ℝ]ℝ) (h:∀i:Ix4,f (eAxis i)=g (eAxis i)) (w:E):f w=g w:=by
    calc
      f w=f (∑i:Ix4,w.ofLp i • eAxis i):=congrArg f (sum_smul_eAxis w).symm
      _=g (∑i:Ix4,w.ofLp i • eAxis i):=by
        rw [map_sum,map_sum]
        exact Finset.sum_congr rfl fun i _=>by rw [f.map_smul,g.map_smul,h i]
      _=g w:=congrArg g (sum_smul_eAxis w)
  have each(i:Ix4)(w:E):B₁ (P₁ (eAxis i)) (P₁ w)=B₀ (P₀ (eAxis i)) (P₀ w):=
    fixed ((B₁ (P₁ (eAxis i))).comp P₁) ((B₀ (P₀ (eAxis i))).comp P₀) (slots i) w
  have whole(a b:E):B (H.flow.eval t z) (D t (L a)) (D t (L b))=B z (L a) (L b):=
    fixed ((B₁.flip (P₁ b)).comp P₁) ((B₀.flip (P₀ b)).comp P₀) (fun i=>each i b) a
  let N:=mfderiv STModel NativeSpaceTimeModel e x
  have rn(w:TVec x):L (N w)=w:=physicalTangent_chart_right_inverse_at_source x x sx w
  have r:=whole (N u) (N v)
  rw [rn,rn] at r
  change B (H.flow.eval t z) (mfderiv STModel STModel (H.flow.eval t) z u) (mfderiv STModel STModel (H.flow.eval t) z v)=B z u v at r
  let left:M→ℝ:=fun p=>B (H.flow.eval t p) (mfderiv STModel STModel (H.flow.eval t) p (show TVec p from u)) (mfderiv STModel STModel (H.flow.eval t) p (show TVec p from v))
  let right:M→ℝ:=fun p=>B p (show TVec p from u) (show TVec p from v)
  have atZ:left z=right z:=r
  exact (congrArg left zx).symm.trans (atZ.trans (congrArg right zx))
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_stationary_flow_preserves_the_genuine_oriented_spacetime_Hodge_dual_of_every_source_two_tensor_invariant_on_the_actual_DOC_at_all_real_times_and_on_all_physical_tangents
