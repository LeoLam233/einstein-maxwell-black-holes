import TOD6_OTHER_END_ACTUAL_AT_THE_TRUE_END_OF_EVERY_SMALL_FIRST_RADIAL_FLIGHT_IN_THE_ORIGINAL_CHART_THE_ACTUAL_TRANSPORTED_NULL_VECTOR_HAS_THE_TIME_JET_WITH_RATE_KAPPA_AGAINST_THE_REAL_DISK_TIME_VELOCITY_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ZERO_HEIGHT_TUBE_READS_ITS_PHYSICAL_RADICAL_CLOCK_AND_NULL_TRANSVERSE_AS_THE_TWO_TRUE_WRITTEN_COLUMNS_AND_UNIT_MIXED_PAIR_AT_EACH_DISPLACED_POINT_R4
import TOD6_OTHER_END_ACTUAL_THE_TRUE_LINEAR_HEIGHT_DERIVATIVE_OF_THE_LONGITUDINAL_METRIC_SLOT_FOLLOWS_FROM_RADICALITY_AND_THE_UNIT_NULL_PAIR_WITHOUT_ASSUMING_A_DIFFERENTIABLE_CLOCK_COEFFICIENT
import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_original_tube_GSS_height_derivative_is_minus_two_times_the_same_physical_clock_and_its_true_radial_orbit_rate
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L:(p:M)→TVec p)
    (E:Fin 2→ℝ→SpaceTimeModel) (lam:(p:M)→TVec p→L[ℝ]ℝ) (κ:ℝ)
    (W:(q:M)→TVec q) (hRate:H.OwnsRealRadialScreenDiskRate γ L E κ)
    (hDyn:let p:=γ 0;∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let p:=γ 0
    let e:=extChartAt STModel p
    ∃ δ>0,∀ a:ℝ×ℝ,‖a‖<δ →
      let B:=H.originalMarkedOrbitDisk γ E a
      let k:=fun t:ℝ => H.originalMarkedOrbitRadial γ L E (a,t)
      let N:=fun t:ℝ => H.originalMarkedOrbitTransverse γ L W E (a,t)
      let Ψ:=H.originalMarkedOrbitTube γ L W E
      let x:OriginalGeneratorTubeParameters:=(0,(a,0))
      let n:OriginalGeneratorTubeParameters:=(1,(0,0))
      let d:OriginalGeneratorTubeParameters:=(0,(0,1))
      ∀ c:ℝ,ContDiffAt ℝ (1+1) (e ∘ Ψ) x → mfderiv RModel STModel B 0 (1:ℝ)=c • k 0 →
        (∀ᶠ t in 𝓝 (0:ℝ),B t∈e.source ∧ MDifferentiableAt RModel STModel B t ∧ H.g (B t) (k t) (N t)=1 ∧
          ∃ u:ℝ,mfderiv RModel STModel B t (1:ℝ)=u • k t) →
        immersionDM (coordTensor H.g p) (e ∘ Ψ) x n d d= -2*c*κ := by
  let p:=γ 0
  let e:=extChartAt STModel p
  obtain ⟨δ,hδ,hK⟩:=H.other_end_actual_at_every_displaced_native_first_disk_point_the_written_transport_time_jet_and_base_time_jet_pay_the_same_clock_rate γ hγ L E lam κ hRate hDyn
  refine ⟨δ,hδ,?_⟩
  intro a ha
  dsimp only
  intro c hC h0 hPhys
  let B:=H.originalMarkedOrbitDisk γ E a
  let k:=fun t:ℝ => H.originalMarkedOrbitRadial γ L E (a,t)
  let K:=fun t:ℝ => chartForward p (B t) (k t)
  let N:=fun t:ℝ => H.originalMarkedOrbitTransverse γ L W E (a,t)
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let x:OriginalGeneratorTubeParameters:=(0,(a,0))
  let n:OriginalGeneratorTubeParameters:=(1,(0,0))
  let d:OriginalGeneratorTubeParameters:=(0,(0,1))
  let q:=fun t:ℝ => ((0,(a,t)):OriginalGeneratorTubeParameters)
  have hqt:Continuous q:=continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hShift(t:ℝ):x+t • d=q t:=by
    change ((0:ℝ)+t • (0:ℝ),(a+t • (0:ℝ×ℝ),(0:ℝ)+t • (1:ℝ)))=(0,(a,t))
    simp only [smul_zero,add_zero,zero_add,smul_eq_mul,mul_one,mul_zero]
  have hCd:ContDiffAt ℝ (1+1) (e ∘ Ψ) (q 0):=hC
  have hNear:∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ (1+1) (e ∘ Ψ) (q t):=hqt.continuousAt.tendsto.eventually (hCd.eventually (by norm_num))
  have hAll:∀ᶠ t in 𝓝 (0:ℝ),(∃ u:ℝ,fderiv ℝ (e ∘ Ψ) (x+t • d) d=u • K t) ∧
      chartB (coordTensor H.g p) (e (Ψ (x+t • d))) (fderiv ℝ (e ∘ Ψ) (x+t • d) n) (K t)=1:=by
    filter_upwards [hPhys,hNear] with t h hD
    obtain ⟨u,hu⟩:=h.2.2.2
    obtain ⟨_,hJ,hN⟩:=H.other_end_actual_displaced_zero_height_tube_columns_give_the_same_physical_clock_multiple_and_unit_cross_pair
      p γ L W E a t u h.1 (hD.differentiableAt (by norm_num)) h.2.1 hu h.2.2.1
    rw [hShift]
    exact ⟨⟨u,hJ⟩,hN⟩
  obtain ⟨hS,J,D,hBJ,hKD,hΓ⟩:=hK a ha
  have ht₀:=hPhys.self_of_nhds
  obtain ⟨hVal,hJ0,_⟩:=H.other_end_actual_displaced_zero_height_tube_columns_give_the_same_physical_clock_multiple_and_unit_cross_pair
    p γ L W E a 0 c hS (hC.differentiableAt (by norm_num)) ht₀.2.1 h0 ht₀.2.2.1
  have hBJ':=H.other_end_actual_second_exponential_at_each_zero_height_point_reads_its_native_transverse_and_the_unmoved_first_disk_time_column
    p γ L W E a 0 hS (hC.differentiableAt (by norm_num))
  have hJ:fderiv ℝ (e ∘ Ψ) x d=J:=hBJ'.2.2.unique hBJ
  have hz:e (Ψ x)∈e.target:=e.map_source ((congrArg (fun t:M => t∈e.source) hVal).mpr hS)
  apply horizon_actual_longitudinal_metric_height_derivative_from_a_true_radical_line_and_a_unit_pair_only
    (coordTensor H.g p) (e ∘ Ψ) x n d K D κ c (actualMetricJetAt H.g H.g_smooth p _ hz)
    (actualWritten_lorentz_det_negative H.g H.lorentz p hz).ne (chartB_symm H.g H.lorentz p _) hC hKD hJ0
    (hAll.mono (fun _ h => h.1)) (hAll.mono (fun _ h => h.2))
  change D+chartGamma (coordTensor H.g p) (e (Ψ x)) (fderiv ℝ (e ∘ Ψ) x d) (K 0)=κ • K 0
  have hVal':Ψ x=B 0:=hVal
  rw [hVal',hJ]
  exact hΓ
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_original_tube_GSS_height_derivative_is_minus_two_times_the_same_physical_clock_and_its_true_radial_orbit_rate
