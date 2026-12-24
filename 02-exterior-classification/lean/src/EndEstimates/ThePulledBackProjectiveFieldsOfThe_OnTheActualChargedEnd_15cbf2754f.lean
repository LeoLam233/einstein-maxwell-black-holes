import C30RTod6TheSameUncutGaussianAndBothPhysicalTangentsCarryTheActualErnstScalarsAndAllFourRankProjectedFieldSlotsInEverySpatialOrder
import C30RSeatSpin.OriginalPhysicalTheSameTrueScaledAmbientMaxwellKomarAndStationaryRowsPayBothFinalHorizontalFluxFormsAndShiftR4

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.Recovery Tod3.StationaryRicci Tod3.C30RSeatFlux
open Tod3.StationaryTransform Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V₃" => SpaceModel
variable {M S:Type*} [TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
    [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- These are the actual spatial coefficients on s, including both original
complex Maxwell forms, the two original real flux forms and the shift. -/
def C30RTod6ActualHorizontalFieldJetsOfTheGivenUncutSection {ι:Type*}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(σ:Q→H.actualOutsideOpen)(θ:ℝ)
    (l:Filter ι)(O K:Set V₃)(s:ι→V₃→M):Prop:=
    let v:=fun t x i=>mfderiv NativeSpaceModel STModel (s t) x (endUnitAxis i)
    let A:=fun t x=>knActualGlobalOriginalHorizontalFirstFieldAt H N σ θ (s t x)
    let B:=fun t x=>knActualGlobalOriginalHorizontalSecondFieldAt H N σ (s t x)
    let R:=fun t x=>knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ (s t x)
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    ∀i j:Ix3,
      C30RTod6EndFieldJets l O K (fun t x=>knActualComplexPhysicalTwoRead (A t x).1 (A t x).2 (v t x i) (v t x j)) ∧
      C30RTod6EndFieldJets l O K (fun t x=>knActualComplexPhysicalTwoRead (B t x).1 (B t x).2 (v t x i) (v t x j)) ∧
      C30RTod6EndFieldJets l O K (fun t x=>(R t x).1 (v t x i) (v t x j)) ∧
      C30RTod6EndFieldJets l O K (fun t x=>(R t x).2 (v t x i) (v t x j)) ∧
      C30RTod6EndFieldJets l O K (fun t x=>met (s t x) (N.a⁻¹ • H.T (s t x)) (v t x i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem c30rTod6_the_actual_original_horizontal_fields_are_measured_on_the_very_same_moving_uncut_graph_in_all_their_spatial_derivatives_including_its_physical_shift
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)(θ:ℝ)(σ:Q→H.actualOutsideOpen)
    (sec:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ σ→∀{ι:Type*}(l:Filter ι)(O K:Set V₃)(op:IsOpen O)(ko:K⊆O)
      (X:ι→E→M)(g:ι→V₃→E)(T:ι→V₃→E),
    let s:=fun t=>X t∘g t
    let J:=fun t x=>mfderiv STModel STModel (X t) (g t x)
    let U:=fun t x=>(1-knActualRawPhysicalMarkedErnst H N (s t x))/2
    let t₀:=fun t x=>N.a⁻¹ • H.T (s t x)
    let q:=fun t x=>1+H.g (s t x) (t₀ t x) (t₀ t x)
    let V:=fun t x i=>fderiv ℝ (g t) x (endUnitAxis i)
    let raw:Ix4→MetricField M:= ![H.F,actualOrientedDual N.orientation H.g H.F,actualOriginalKillingTensor H,
          actualOrientedDual N.orientation H.g (actualOriginalKillingTensor H)]
    (∀t x,x∈O→(∃p,s t x=(σ p).val) ∧ ContMDiffAt STModel STModel ∞ (X t) (g t x) ∧
       J t x (T t x)=t₀ t x ∧ (1:ℝ)/4≤(U t x).re ∧ (1:ℝ)/2≤q t x)→
    C30RTod6EndFieldJets l O K g→
    (∀a:Ix4,∀i:Ix3,C30RTod6EndFieldJets l O K (fun t x=>V t x i a))→
    (∀a:Ix4,C30RTod6EndFieldJets l O K (fun t x=>T t x a))→
    (∀F:MetricField M,F=H.g ∨ (∃i,F=raw i)→∀a b:Ix4,C30RTod6EndFieldJets l O K
       (fun t x=>restMassActualNativeSpacetimeTensorPull (X t) F (g t x) a b))→
    C30RTod6EndFieldJets l O K (fun t x=>N.electric (s t x))→
    C30RTod6EndFieldJets l O K (fun t x=>N.magnetic (s t x))→
    C30RTod6EndFieldJets l O K (fun t x=>N.twist (s t x))→
    C30RTod6ActualHorizontalFieldJetsOfTheGivenUncutSection N σ θ l O K s:=by
  letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
  intro sm ι l O K op ko X g T s J U t₀ q V raw h gs vs ts fs es bs ps
  let clock:=actualRecoveryOriginalSectionClock H N σ
  let dt:=fun t x=>mfderiv STModel RModel clock (s t x)
  let v:=fun t x i=>mfderiv NativeSpaceModel STModel (s t) x (endUnitAxis i)
  have inside(t:ι)(x:V₃)(hx:x∈O):s t x∈H.outside:=by
    obtain ⟨y,hy⟩:=(h t x hx).1
    rw [hy]; exact (σ y).property
  have all(t:ι)(x:V₃)(hx:x∈O): (∀i,J t x (V t x i)=v t x i) ∧ (∀i,dt t x (v t x i)=0) ∧ dt t x (t₀ t x)=1 :=by
    have dg:=((gs.1 t).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have gd:MDifferentiableAt NativeSpaceModel STModel (g t) x:=mdifferentiableAt_iff_differentiableAt.mpr dg
    have xd:=((h t x hx).2.1).mdifferentiableAt (by simp)
    have ds:MDifferentiableAt NativeSpaceModel STModel (s t) x:=xd.comp x gd
    have cols(i:Ix3):J t x (V t x i)=v t x i:=by
      change _=mfderiv NativeSpaceModel STModel (X t∘g t) x (endUnitAxis i)
      rw [mfderiv_comp x xd gd,mfderiv_eq_fderiv];rfl
    let xx:H.actualOutsideOpen:=⟨s t x,inside t x hx⟩
    have cd:MDifferentiableAt STModel RModel clock (s t x):=
      (kn_actual_the_original_clock_of_one_smooth_physical_section_is_smooth_on_the_whole_actual_DOC_before_choosing_an_orbit_chart H N σ sm xx).mdifferentiableAt (by simp)
    have germ:clock∘s t=ᶠ[𝓝 x] (fun _:V₃=>(0:ℝ)):=by
      filter_upwards [op.mem_nhds hx] with y hy
      obtain ⟨r,rr⟩:=(h t y hy).1
      change clock (s t y)=0
      rw [rr]
      exact (from_the_original_ADM_clock_and_true_smooth_section_alone_its_tangent_time_rows_and_Killing_time_row_are_exact H N σ sec sm r).1
    have zero:mfderiv NativeSpaceModel RModel (clock∘s t) x=0:=by
      rw [mfderiv_eq_fderiv,germ.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv] <;> rfl
    rw [mfderiv_comp x cd ds] at zero
    exact ⟨cols,fun i=>congrArg (fun L:V₃→L[ℝ]ℝ=>L (endUnitAxis i)) zero,
      kn_actual_every_original_DOC_point_reads_the_section_clocks_native_differential_on_the_ADM_time_normalized_genuine_Killing_field_as_exactly_one_before_choosing_any_spatial_atlas H N σ xx sm⟩
  let φ:=fun t x=>Complex.mk (Real.cos θ) (Real.sin θ)*knActualOriginalCoulombPotentialAt H N (s t x)
  let rank:=fun t x=>knActualPhysicalClockFreeHorizontalFaceRank (H.g (s t x)) (t₀ t x)
  let F:=fun t x=>actualSameFinalOriginalFourPhysicalFormSlots H N θ (s t x)
  let guard:=fun t x (hx:x∈O)=>(h t x hx).2.2.2
  intro i j
  let a:=fun t x=>V t x i
  let b:=fun t x=>V t x j
  let f:=fun (k:Ix4) t x=> F t x k (rank t x (J t x (a t x))) (rank t x (J t x (b t x)))
  let leg:=fun t x=>H.g (s t x) (t₀ t x) (J t x (a t x))
  obtain ⟨us,phs,qs,legs,fjs⟩:=c30rTod6_the_true_Ernst_scalars_and_four_corrected_original_fields_on_the_actual_rank_projected_moving_tangents_have_bounded_jets_of_every_spatial_order
      N one θ l O K op ko X g T a b (fun t x hx=>⟨inside t x hx,(h t x hx).2.2⟩)
      ts (fun k=>vs k i) (fun k=>vs k j) fs es bs ps
  obtain ⟨r₁,r₂,rΩ,rβ,rx⟩:=c30rTod6_the_two_original_horizontal_projective_Maxwell_pairs_and_their_actual_curvature_electric_and_stationary_rows_keep_all_the_measured_spatial_derivatives
      l O K op ko U φ q leg f us phs qs legs fjs guard
  have hit(t:ι)(x:V₃)(hx:x∈O):U t x≠0:=by
    intro eq;have val:=(guard t x hx).1;simp only [eq,Complex.zero_re] at val;linarith
  have pair(t:ι)(x:V₃)(hx:x∈O):=kn_actual_the_full_original_horizontal_projective_pair_and_Dirac_currents_on_the_two_actual_spatial_tangents_of_any_section_are_exactly_the_clock_free_original_Faraday_and_Komar_values_with_the_true_marked_quotients
      H N σ θ (s t x) (J t x (a t x)) (J t x (b t x)) (hit t x hx)
      (by change dt t x (J t x (V t x i))=0; rw [(all t x hx).1 i];exact (all t x hx).2.1 i)
      (by change dt t x (J t x (V t x j))=0; rw [(all t x hx).1 j];exact (all t x hx).2.1 j)
  have move(t:ι)(x:V₃)(hx:x∈O){Z:Type}(F₂:TVec (s t x)→TVec (s t x)→Z):
      F₂ (v t x i) (v t x j)=F₂ (J t x (a t x)) (J t x (b t x)):=
    congrArg₂ F₂ ((all t x hx).1 i).symm ((all t x hx).1 j).symm
  refine ⟨r₁.eqOn op ko ?_,r₂.eqOn op ko ?_,rΩ.eqOn op ko ?_,rβ.eqOn op ko ?_,rx.eqOn op ko ?_⟩
  · intro t x hx
    let Z:=knActualGlobalOriginalHorizontalFirstFieldAt H N σ θ (s t x)
    exact (move t x hx (Z:=ℂ) (knActualComplexPhysicalTwoRead Z.1 Z.2)).trans (pair t x hx).2.1
  · intro t x hx
    let Z:=knActualGlobalOriginalHorizontalSecondFieldAt H N σ (s t x)
    exact (move t x hx (Z:=ℂ) (knActualComplexPhysicalTwoRead Z.1 Z.2)).trans (pair t x hx).1
  · intro t x hx
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ (s t x)
    exact (move t x hx (Z:=ℝ) (fun u v=>R.1 u v)).trans (pair t x hx).2.2.1
  · intro t x hx
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H N σ θ (s t x)
    exact (move t x hx (Z:=ℝ) (fun u v=>R.2 u v)).trans (pair t x hx).2.2.2
  · intro t x hx
    have xU:=hit t x hx
    let δ:=Complex.normSq (chiAngle (U t x) (Real.pi/2))
    have dz:δ≠0:=by
      change Complex.normSq (chiAngle (U t x) (Real.pi/2))≠0
      change Complex.normSq (U t x + (Real.cos (Real.pi/2):ℂ)*(1-U t x))≠0
      simpa using (Complex.normSq_pos.mpr xU).ne'
    have qz:q t x≠0:=((show (0:ℝ)<1/2 by norm_num).trans_le (guard t x hx).2).ne'
    have sym:=actualMetric_symmetry H.g H.lorentz (s t x) (v t x i) (t₀ t x)
    have idn:=kn_actual_the_original_clock_free_finite_face_rank_simultaneously_gives_the_true_shift_covector_and_all_spatial_metric_entries_on_every_tangent_to_the_same_section_without_any_extension_of_its_four_dimensional_stationary_clock
       (H.g (s t x)) (t₀ t x) (dt t x) δ dz qz (all t x hx).2.2 (v t x i) (v t x i)
       ((all t x hx).2.1 i) ((all t x hx).2.1 i) sym
    change knActualOriginalSectionTransformedMetricCLM (H.g (s t x)) (t₀ t x) (dt t x) δ (t₀ t x) (v t x i)=leg t x/q t x
    exact idn.2.1.trans (congrArg (fun L:TVec (s t x)=>H.g (s t x) (t₀ t x) L/q t x) ((all t x hx).1 i).symm)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_original_horizontal_fields_are_measured_on_the_very_same_moving_uncut_graph_in_all_their_spatial_derivatives_including_its_physical_shift
