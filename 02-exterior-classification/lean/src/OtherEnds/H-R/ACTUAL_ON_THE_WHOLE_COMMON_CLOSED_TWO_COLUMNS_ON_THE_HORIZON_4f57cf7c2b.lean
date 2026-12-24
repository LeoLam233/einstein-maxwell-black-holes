import TOD6_OTHER_END_ACTUAL_EVERY_PAIR_OF_FIXED_PHYSICAL_TUBE_COLUMNS_HAS_ONE_NATIVE_UNIFORM_FIRST_HEIGHT_DERIVATIVE_BOUND_ON_WHOLE_RADIAL_INTERVALS_AND_THE_SAME_ORIGINAL_INTRINSIC_METRIC_VALUE_THROUGHOUT
import TOD6_HORIZON_GENERATOR_ACTUAL_MIXED_SLOTS_UNIFORM_LINEAR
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

theorem ClassificationInput.other_end_actual_two_fixed_physical_tube_columns_pay_a_uniform_linear_height_variation_for_their_intrinsic_metric_on_a_whole_closed_screen_disk
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    (x₁ x₂:OriginalGeneratorTubeParameters) (γ:P→ℝ→M) (hγ:∀ x,Continuous (γ x)) (hb:Continuous (fun x:P => γ x 0))
    (L W:(p:M)→TVec p) (E:P→Fin 2→ℝ→SpaceTimeModel)
    (hW:∀ j:M,∀ u∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (writtenTime W j) u)
    (hSc:∀ x:P,let p:=γ x 0;LightScreen (H.g p) (L p) (E x 0 0) (E x 1 0))
    (hPair:∀ x:P,let p:=γ x 0;H.g p (L p) (W p)≠0)
    (hState:∀ x:P,ContinuousAt (fun y:P => writtenOriginalMarkedFrame (γ y) L (E y) (γ x 0) 0) x)
    (hDyn:∀ x:P,∀ j:M,∀ t:ℝ,γ x t∈(extChartAt STModel j).source →
      let Z:=writtenOriginalMarkedFrame (γ x) L (E x) j
      let G:=originalMarkedFrameField (coordTensor H.g j) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) j)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    ∃ R C:ℝ,0<R ∧ 0≤C ∧ ∀ y:P,∀ b:ℝ×ℝ,‖b‖≤R →
      let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
      let G:=fun r:ℝ => H.g (Ψ (r,(b,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) x₁) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) x₂)
      ∀ r∈Icc (0:ℝ) R,|G r-G 0|≤C*r := by
  obtain ⟨I,δ,C,hδ,hC,h⟩:=H.other_end_actual_two_selected_intrinsic_tube_columns_have_a_uniform_first_height_derivative_bound_in_one_true_chart_for_each_whole_segment
    x₁ x₂ γ hγ hb L W E hW hSc hPair hState hDyn
  let R:ℝ:=δ/2
  have hR:0<R:=half_pos hδ
  have hRD:R<δ:=half_lt_self hδ
  refine ⟨R,C,hR,hC,?_⟩
  intro y
  obtain ⟨x,_,hMesh⟩:=h y
  intro b hb'
  dsimp only
  let j:=γ x 0
  let Ψ:=H.originalMarkedOrbitTube (γ y) L W (E y)
  let G:=fun r:ℝ => H.g (Ψ (r,(b,0))) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) x₁) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ (r,(b,0)) x₂)
  let Z:=writtenOriginalMarkedFrame (γ y) L (E y) j 0
  let f:=H.originalMetricOfTwoMarkedTubeColumns j W x₁ x₂
  let line:=fun r:ℝ => ((r,(b,Z)):NativeMarkedSlotState)
  let g:=fun r:ℝ => f (line r)
  let d₁:=fun r:ℝ => actualMarkedSlotRadialJet f (line r)
  have hNear(t:ℝ)(ht:|t|<δ):‖((t,b):ℝ×(ℝ×ℝ))‖<δ:=by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_lt ht (hb'.trans_lt hRD)
  have hAll(t:ℝ)(ht:|t|<δ):ContDiffAt ℝ (1+1) f (line t) ∧ g t=G t ∧ |d₁ t|≤C:=hMesh (t,b) (hNear t ht)
  have hI(t:ℝ)(ht:t∈Icc (0:ℝ) R):|t|<δ:=by rw [abs_of_nonneg ht.1];exact ht.2.trans_lt hRD
  have hL(t:ℝ):HasDerivAt line originalMarkedSlotHeightDirection t:=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (b,Z))
  have hJ(t:ℝ)(ht:|t|<δ):ContDiffAt ℝ 1 (actualMarkedSlotRadialJet f) (line t):=
    ((hAll t ht).1.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hD(t:ℝ)(ht:|t|<δ):HasDerivAt g (d₁ t) t:=by
    have dh:HasFDerivAt f (fderiv ℝ f (line t)) (line t):=
      ((hAll t ht).1.differentiableAt (by norm_num)).hasFDerivAt
    exact dh.comp_hasDerivAt_of_eq t (hL t) rfl
  change ∀ r∈Icc (0:ℝ) R,|G r-G 0|≤C*r
  intro r hr
  have hsub:Icc (0:ℝ) r⊆Icc 0 R:=Icc_subset_Icc le_rfl hr.2
  have hC₁:ContinuousOn d₁ (Icc (0:ℝ) r):=by
    intro t ht
    exact ((hJ t (hI t (hsub ht))).continuousAt.comp (f:=line) (hL t).continuousAt).continuousWithinAt
  have hEst:=original_wedge_interval_motion g d₁ r C hr.1
    (fun t ht => (hD t (hI t (hsub ht))).continuousAt.continuousWithinAt) hC₁
    (fun t ht => hD t (hI t (hsub ⟨ht.1.le,ht.2.le⟩)))
    (fun t ht => by rw [Real.norm_eq_abs];exact (hAll t (hI t (hsub ht))).2.2)
  have h0:|(0:ℝ)|<δ:=by simpa only [abs_zero] using hδ
  rw [←(hAll r (hI r hr)).2.1,←(hAll 0 h0).2.1]
  simpa only [Real.norm_eq_abs,mul_comm] using hEst
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_two_fixed_physical_tube_columns_pay_a_uniform_linear_height_variation_for_their_intrinsic_metric_on_a_whole_closed_screen_disk
