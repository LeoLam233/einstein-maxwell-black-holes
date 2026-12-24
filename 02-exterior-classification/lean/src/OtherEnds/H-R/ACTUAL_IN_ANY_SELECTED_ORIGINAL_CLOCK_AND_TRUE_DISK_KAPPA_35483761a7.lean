import TOD6_OTHER_END_ACTUAL_ON_THE_SAME_PHYSICAL_ORDINARY_DISK_THE_TRUE_ZERO_HEIGHT_DERIVATIVE_OF_GSS_IS_MINUS_TWICE_THE_PHYSICAL_CLOCK_TIMES_THE_ORIGINAL_BOUNDED_NONAFFINITY_R5
open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_native_zero_height_GSS_slope_is_the_true_minus_two_clock_rate_in_any_genuine_chart_with_the_own_displaced_radial_time_jet
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (κ:ℝ) (a:ℝ×ℝ) :
    let e:=extChartAt STModel p
    let B:=H.originalMarkedOrbitDisk γ E a
    let k:=fun t:ℝ => H.originalMarkedOrbitRadial γ L E (a,t)
    let K:=fun t:ℝ => chartForward p (B t) (k t)
    let N:=fun t:ℝ => H.originalMarkedOrbitTransverse γ L W E (a,t)
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let x:OriginalGeneratorTubeParameters:=(0,(a,0))
    let n:OriginalGeneratorTubeParameters:=(1,(0,0))
    let d:OriginalGeneratorTubeParameters:=(0,(0,1))
    (B 0∈e.source ∧ ∃ J D:SpaceTimeModel,HasDerivAt (e ∘ B) J 0 ∧ HasDerivAt K D 0 ∧
      D+chartGamma (coordTensor H.g p) (e (B 0)) J (K 0)=κ • K 0) →
    ∀ c:ℝ,ContDiffAt ℝ (1+1) (e ∘ Ψ) x → mfderiv RModel STModel B 0 (1:ℝ)=c • k 0 →
      (∀ᶠ t in 𝓝 (0:ℝ),B t∈e.source ∧ MDifferentiableAt RModel STModel B t ∧ H.g (B t) (k t) (N t)=1 ∧
        ∃ u:ℝ,mfderiv RModel STModel B t (1:ℝ)=u • k t) →
      immersionDM (coordTensor H.g p) (e ∘ Ψ) x n d d= -2*c*κ := by
  dsimp only
  intro hK c hC h0 hPhys
  let e:=extChartAt STModel p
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
  obtain ⟨hS,J,D,hBJ,hKD,hΓ⟩:=hK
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
#print axioms EMClassification.ClassificationInput.other_end_actual_native_zero_height_GSS_slope_is_the_true_minus_two_clock_rate_in_any_genuine_chart_with_the_own_displaced_radial_time_jet
