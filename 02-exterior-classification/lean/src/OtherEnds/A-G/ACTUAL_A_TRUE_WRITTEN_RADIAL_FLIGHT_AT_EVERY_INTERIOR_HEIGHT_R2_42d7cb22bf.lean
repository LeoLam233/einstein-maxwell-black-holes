import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_PAYS_AFFINE_SLOT_R3
import TOD6_OTHER_END_ACTUAL_A_TRUE_TUBE_THAT_IS_TWICE_DIFFERENTIABLE_IN_ONE_PHYSICAL_CHART_HAS_A_SOURCE_GERM_AND_THE_SAME_TWO_REGULAR_DERIVATIVES_IN_EVERY_OTHER_PHYSICAL_CHART_CONTAINING_THE_EVENT
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]



theorem ClassificationInput.other_end_actual_one_genuine_extended_null_flight_of_the_second_exponential_pays_the_true_intrinsic_radial_radial_metric_at_every_interior_height
    (H:ClassificationInput (M:=M) (S:=S)) (F:OriginalGeneratorTubeParameters→M) (a:ℝ×ℝ) (s r d:ℝ)
    (j p b:M) (N:TVec b) (hj:b∈(extChartAt STModel j).source) (hN:H.g b N N=0) (hd:0<d)
    (c:ℝ→GeodesicState) (hc:TrueGeodesicArc (coordTensor H.g j) (extChartAt STModel j).target c (Icc (-d) d))
    (hi:c 0=phaseIn j (b,N)) (hLine:∀ t∈Icc (-d) d,F (t,(a,s))∈(extChartAt STModel j).source ∧ (extChartAt STModel j) (F (t,(a,s)))=(c t).1)
    (hr:|r|<d) :
    let q:OriginalGeneratorTubeParameters:=(r,(a,s))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    (∀ᶠ x in 𝓝 q,F x∈(extChartAt STModel p).source) → ContDiffAt ℝ (1+1) ((extChartAt STModel p) ∘ F) q →
      H.g (F q) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F q n) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F q n)=0 := by
  dsimp only
  intro hS hD
  let e:=extChartAt STModel j
  let q:OriginalGeneratorTubeParameters:=(r,(a,s))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let line:=fun t:ℝ => ((t,(a,s)):OriginalGeneratorTubeParameters)
  have hr':r∈Ioo (-d) d:=abs_lt.mp hr
  have hI:r∈Icc (-d) d:=⟨hr'.1.le,hr'.2.le⟩
  obtain ⟨hs,hD'⟩:=other_end_actual_C2_of_one_genuine_tube_room_is_C2_in_every_other_original_chart_at_that_event F q p j hS hD (hLine r hI).1
  let G:=coordTensor H.g j
  have hZero:chartB G (c 0).1 (c 0).2 (c 0).2=0:=by
    rw [hi]
    change chartB (coordTensor H.g j) (e b) (chartForward j b N) (chartForward j b N)=0
    rw [chartB_read_at_source H.g j b hj,chartBackward_forward j b hj];exact hN
  have hEr:=horizon_actual_radial_affine_null_all_written_room (a:=-d) (b:=d) (neg_nonpos.mpr hd.le) hd.le hc
    (actualRegularWrittenMetric H.g H.g_smooth H.lorentz j (Subset.refl _)) hZero r hI
  have hN' : Icc (-d) d∈𝓝 r:=Icc_mem_nhds hr'.1 hr'.2
  have hJ:HasDerivAt line n r:=(hasDerivAt_id' r).prodMk (hasDerivAt_const r (a,s))
  have hF':DifferentiableAt ℝ (e ∘ F) q:=hD'.differentiableAt (by norm_num)
  have hP:=hF'.hasFDerivAt.comp_hasDerivAt_of_eq r hJ (show line r=q from rfl)
  have hRead:(fun t:ℝ => (c t).1)=ᶠ[𝓝 r] (e ∘ F) ∘ line:=by
    filter_upwards [hN'] with t ht using (hLine t ht).2.symm
  have hv:fderiv ℝ (e ∘ F) q n=(c r).2:=(hP.congr_of_eventuallyEq hRead).unique (hc.position_jet hI)
  have hM:=H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives j F q n n hs hF'
  rw [←hM.2]
  change chartB G (e (F q)) (fderiv ℝ (e ∘ F) q n) (fderiv ℝ (e ∘ F) q n)=0
  rw [(hLine r hI).2,hv];exact hEr
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_genuine_extended_null_flight_of_the_second_exponential_pays_the_true_intrinsic_radial_radial_metric_at_every_interior_height
