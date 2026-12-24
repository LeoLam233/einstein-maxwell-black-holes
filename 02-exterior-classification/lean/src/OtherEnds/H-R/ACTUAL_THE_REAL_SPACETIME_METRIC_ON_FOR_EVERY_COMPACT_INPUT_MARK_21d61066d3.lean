import TOD6_OTHER_END_ACTUAL_THE_SAME_UNIFORM_RADIAL_HESSIAN_AND_ONE_FIXED_CHART_PER_MARK_HOLD_FOR_THE_INTRINSIC_PHYSICAL_GSS_OF_THE_REAL_FOUR_DIMENSIONAL_TUBE_WITHOUT_CHANGING_CHARTS_OR_RENAMING_VELOCITIES
import TOD6_OTHER_END_ACTUAL_A_TRUE_LONGITUDINAL_SCALAR_WITH_ITS_ACTUAL_FIRST_RADIAL_JET_HAS_A_UNIFORM_QUADRATIC_REMAINDER_ON_THE_CLOSED_INTERVAL_FROM_THE_PHYSICAL_SECOND_JET_BOUND_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_intrinsic_GSS_on_the_very_same_manifold_derivative_has_uniform_quadratic_error_with_its_true_first_height_derivative_on_a_closed_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ y:P,∀ b:ℝ×ℝ,‖b‖<R →
      let d:OriginalGeneratorTubeParameters:=(0,(0,1))
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let G:=fun r:ℝ => H.g (Ψ (r,(b,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) d) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) d)
      HasDerivAt G (deriv G 0) 0 ∧ ∀ r∈Icc (0:ℝ) R,|G r-G 0-deriv G 0*r|≤C*r^2 := by
  obtain ⟨I,δ,C,hδ,hC,h⟩:=H.other_end_actual_intrinsic_physical_longitudinal_tube_metric_has_a_uniform_radial_hessian_in_a_single_chart_for_each_entire_closed_segment
    γ hγ hb L W E hW hSc hPair hState hDyn
  let R:ℝ:=δ/2
  have hR:0<R:=half_pos hδ
  have hRD:R<δ:=half_lt_self hδ
  refine ⟨R,C,hR,hC,?_⟩
  intro y
  obtain ⟨x,_,hMesh⟩:=h y
  intro b hb'
  dsimp only
  let j:=γ x 0
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let G:=fun r:ℝ => H.g (Ψ (r,(b,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) d) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) d)
  let Z:=writtenOriginalMarkedFrame (γ y) L (E y) j 0
  let f:=H.originalGSSAtMarkedTubeState j W
  let line:=fun r:ℝ => ((r,(b,Z)):NativeMarkedSlotState)
  let g:=fun r:ℝ => f (line r)
  let d₁:=fun r:ℝ => actualMarkedSlotRadialJet f (line r)
  let d₂:=fun r:ℝ => actualMarkedSlotRadialJet (actualMarkedSlotRadialJet f) (line r)
  have hNear(t:ℝ)(ht:|t|<δ):‖((t,b):ℝ×(ℝ×ℝ))‖<δ:=by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_lt ht (hb'.trans hRD)
  have hAll(t:ℝ)(ht:|t|<δ):ContDiffAt ℝ (1+1) f (line t) ∧ g t=G t ∧ |d₂ t|≤C:=hMesh (t,b) (hNear t ht)
  have hI(t:ℝ)(ht:t∈Icc (0:ℝ) R):|t|<δ:=by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt hRD
  have hL(t:ℝ):HasDerivAt line originalMarkedSlotHeightDirection t:=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (b,Z))
  have hJ(t:ℝ)(ht:|t|<δ):ContDiffAt ℝ 1 (actualMarkedSlotRadialJet f) (line t):=
    ((hAll t ht).1.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hD(t:ℝ)(ht:|t|<δ):HasDerivAt g (d₁ t) t:=by
    have dh:HasFDerivAt f (fderiv ℝ f (line t)) (line t):=
      ((hAll t ht).1.differentiableAt (by norm_num)).hasFDerivAt
    exact dh.comp_hasDerivAt_of_eq t (hL t) rfl
  have hD'(t:ℝ)(ht:|t|<δ):HasDerivAt d₁ (d₂ t) t:=by
    have dh:HasFDerivAt (actualMarkedSlotRadialJet f) (fderiv ℝ (actualMarkedSlotRadialJet f) (line t)) (line t):=
      ((hJ t ht).differentiableAt (by norm_num)).hasFDerivAt
    exact dh.comp_hasDerivAt_of_eq t (hL t) rfl
  have hCC:ContinuousOn d₂ (Icc (0:ℝ) R):=by
    intro t ht
    have hj:ContDiffAt ℝ 0 (actualMarkedSlotRadialJet (actualMarkedSlotRadialJet f)) (line t):=
      ((hJ t (hI t ht)).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    exact (hj.continuousAt.comp (f:=line) (hL t).continuousAt).continuousWithinAt
  have hO(t:ℝ)(ht:t∈Ioo (0:ℝ) R):|t|<δ:=hI t ⟨ht.1.le,ht.2.le⟩
  have h0:|(0:ℝ)|<δ:=by simpa only [abs_zero] using hδ
  have hS:G =ᶠ[𝓝 (0:ℝ)] g:=by
    have hN:∀ᶠ t:ℝ in 𝓝 0,|t|<δ:=continuous_id.continuousAt.abs.eventually (Iio_mem_nhds h0)
    filter_upwards [hN] with t ht using (hAll t ht).2.1.symm
  have hG:HasDerivAt G (d₁ 0) 0:=(hD 0 h0).congr_of_eventuallyEq hS
  have hEst:=horizon_actual_original_longitudinal_scalar_pays_a_uniform_centered_quadratic_remainder_with_its_own_slope
    g d₁ d₂ R C hR.le hC (fun t ht => (hD t (hI t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hD' t (hI t ht)).continuousAt.continuousWithinAt) hCC
    (fun t ht => hD t (hO t ht)) (fun t ht => hD' t (hO t ht)) (fun t ht => (hAll t (hI t ht)).2.2)
  change HasDerivAt G (deriv G 0) 0 ∧ ∀ r∈Icc (0:ℝ) R,|G r-G 0-deriv G 0*r|≤C*r^2
  rw [hG.deriv]
  refine ⟨hG,?_⟩
  intro r hr
  rw [←(hAll r (hI r hr)).2.1,←(hAll 0 h0).2.1]
  exact hEst r hr

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_intrinsic_GSS_on_the_very_same_manifold_derivative_has_uniform_quadratic_error_with_its_true_first_height_derivative_on_a_closed_disk
