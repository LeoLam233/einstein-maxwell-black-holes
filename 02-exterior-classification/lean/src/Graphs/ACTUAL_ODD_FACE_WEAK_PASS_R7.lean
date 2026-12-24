import TOD4_GRAPH_ACTUAL_ODD_FACE_PRODUCT_PRICE_R5

/-! Complete the signed weak reflection on the same
physical chart by a dominated shrinking collar. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraphFace_integral_restrict_if_zero_out
    (U : Set SpaceModel) (m : MeasurableSet U) (f : SpaceModel→ℝ)
    (z : ∀ x∉U,f x=0) : (∫ x,f x)=(∫ x in U,f x) := by
  rw [←integral_indicator m]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x∈U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,z x hx]

theorem actualGraphFace_integrand_vanish_of_no_support
    (F : SpaceModel→Ix3→ℝ) (G φ : SpaceModel→ℝ) (x : SpaceModel)
    (h : x∉tsupport φ) : stationaryGraphWeakIntegrand F G φ x=0 := by
  simp [stationaryGraphWeakIntegrand,fderiv_of_notMem_tsupport ℝ h,image_eq_zero_of_notMem_tsupport h]

set_option maxHeartbeats 1500000 in
theorem actualGraphFace_true_odd_weak_pass
    (U K : Set SpaceModel) (Ks : IsCompact K) (kU : K⊆U)
    (J : MapsTo actualGraphFaceReflect K K)
    (F : SpaceModel→Ix3→ℝ) (G ψ : SpaceModel→ℝ)
    (ψC : ContDiff ℝ ∞ ψ) (ψs : tsupport ψ⊆K)
    (Fᵢ : ∀ i,IntegrableOn (fun x=>F x i) K volume) (Gᵢ : IntegrableOn G K volume)
    (fi : Integrable (stationaryGraphWeakIntegrand F G ψ) volume)
    (hF : ∀ x i,F (actualGraphFaceReflect x) i= -(actualGraphFaceSign i)*F x i)
    (hG : ∀ x,G (actualGraphFaceReflect x)= -G x)
    (W : ∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      tsupport φ⊆U ∩ actualGraphFaceHalf→(∫ x,stationaryGraphWeakIntegrand F G φ x)=0) :
    (∫ x,stationaryGraphWeakIntegrand F G ψ x)=0 := by
  let P := actualGraphFaceHalf
  let O := K∩P
  let μ := (volume : Measure SpaceModel).restrict O
  let q := actualGraphFaceOddTest ψ
  let ε := fun n : ℕ=>1/((n:ℝ)+1)
  let φ := fun n=>actualGraphFaceCutOddTest ψ (ε n)
  let w := fun n=>stationaryGraphWeakIntegrand F G (φ n)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have ε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ψK : HasCompactSupport ψ := Ks.of_isClosed_subset isClosed_closure ψs
  obtain ⟨qC,qK⟩ := actualGraphFaceOddTest_compact_smooth ψ ψC ψK
  have qS : tsupport q⊆K := by
    apply closure_minimal _ Ks.isClosed
    intro x hx
    by_contra h
    have j : actualGraphFaceReflect x∉K := by
      intro e
      have p := J e
      rw [actualGraphFaceReflect_involutive x] at p
      exact h p
    exact hx (by
      change ψ x-ψ (actualGraphFaceReflect x)=0
      rw [image_eq_zero_of_notMem_tsupport (fun e=>h (ψs e)),
        image_eq_zero_of_notMem_tsupport (fun e=>j (ψs e)),sub_self])
  have mP : MeasurableSet P := actualGraphFaceHalf_open.measurableSet
  have mO : MeasurableSet O := Ks.measurableSet.inter mP
  have fO (i : Ix3) : Integrable (fun x=>F x i) μ := (Fᵢ i).mono_set inter_subset_left
  have gO : Integrable G μ := Gᵢ.mono_set inter_subset_left
  have φC (n : ℕ) : ContDiff ℝ ∞ (φ n) := (actualGraphFaceHalfSwitch_smooth _).mul qC
  have φK (n : ℕ) : HasCompactSupport (φ n) := by
    apply Ks.of_isClosed_subset isClosed_closure
    exact (actualGraphFace_cutOddTest_local_support K Ks.isClosed J ψ ψs (ε n) (hε n)).trans inter_subset_left
  have φS (n : ℕ) : tsupport (φ n)⊆O :=
    actualGraphFace_cutOddTest_local_support K Ks.isClosed J ψ ψs (ε n) (hε n)
  have zero (n : ℕ) : (∫ x,w n x ∂μ)=0 := by
    have a := W (φ n) (φC n) (φK n) (fun x hx=>⟨kU (φS n hx).1,(φS n hx).2⟩)
    rw [actualGraphFace_integral_restrict_if_zero_out O mO (w n)
      (fun x hx=>actualGraphFace_integrand_vanish_of_no_support F G (φ n) x (fun p=>hx (φS n p)))] at a
    exact a
  obtain ⟨B,B₀,BP⟩ := actualGraphFace_cutOddTest_common_true_price ψ ψC ψK
  let M := fun x=>∑ i : Ix3,B*|F x i|+B*|G x|
  have mi : Integrable M μ := by
    unfold M
    exact (integrable_finsetSum _ (fun i _=>(fO i).abs.const_mul B)).add (gO.abs.const_mul B)
  have ms (n : ℕ) : AEStronglyMeasurable (w n) μ := by
    have H (i : Ix3) : Continuous (chartDirectional (endUnitAxis i) (φ n)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous.comp
        ((φC n).continuous_fderiv (by simp)))
    have Hsum : AEStronglyMeasurable (fun x=>∑ i : Ix3,F x i*chartDirectional (endUnitAxis i) (φ n) x) μ := by
      convert Finset.aestronglyMeasurable_sum (Finset.univ : Finset Ix3)
        (fun i _=>(fO i).aestronglyMeasurable.mul (H i).measurable.aestronglyMeasurable) using 1
      funext x
      rw [Finset.sum_apply]
      rfl
    exact Hsum.add (gO.aestronglyMeasurable.mul (φC n).continuous.measurable.aestronglyMeasurable)
  have b (n : ℕ) : ∀ᵐ x ∂μ,‖w n x‖≤M x := by
    apply Eventually.of_forall
    intro x
    have h (i : Ix3) : |F x i*chartDirectional (endUnitAxis i) (φ n) x|≤B*|F x i| := by
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left ((BP (ε n) (hε n) x).2 i) (abs_nonneg _)
    have q : |G x*φ n x|≤B*|G x| := by
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left ((BP (ε n) (hε n) x).1) (abs_nonneg _)
    change |(∑ i : Ix3,F x i*chartDirectional (endUnitAxis i) (φ n) x)+G x*φ n x|≤M x
    unfold M
    exact (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>h i))) q)
  have T : ∀ᵐ x ∂μ,Tendsto (fun n=>w n x) atTop (𝓝 (stationaryGraphWeakIntegrand F G q x)) := by
    filter_upwards [ae_restrict_mem mO] with x hx
    have px : 0<x 0 := hx.2
    have C := (ε₀.const_mul (2:ℝ)).eventually (Iio_mem_nhds (by simpa only [mul_zero] using px))
    apply tendsto_const_nhds.congr'
    filter_upwards [C] with n hn
    have p := actualGraphFaceHalfSwitch_plateau (ε n) (hε n) x hn
    have e : φ n=ᶠ[𝓝 x] q := p.mono (fun y hy=>by
      change actualGraphFaceHalfSwitch (ε n) y*q y=q y
      rw [hy,one_mul])
    simp only [w,stationaryGraphWeakIntegrand,e.fderiv_eq,e.self_of_nhds]
  have Y := tendsto_integral_of_dominated_convergence M ms mi b T
  have e : (fun n=>∫ x,w n x ∂μ)=(fun _=>0) := funext zero
  rw [e] at Y
  have Z := tendsto_nhds_unique tendsto_const_nhds Y
  rw [actualGraphFace_actual_weak_integral_is_odd_half F G ψ (ψC.differentiable (by simp)) hF hG fi]
  change (∫ x in P,stationaryGraphWeakIntegrand F G q x)=0
  have fold : (∫ x in P,stationaryGraphWeakIntegrand F G q x)=
      (∫ x,stationaryGraphWeakIntegrand F G q x ∂μ) := by
    have s : (P.indicator (stationaryGraphWeakIntegrand F G q))=
        O.indicator (stationaryGraphWeakIntegrand F G q) := by
      funext x
      by_cases hP : x∈P
      · rw [indicator_of_mem hP]
        by_cases hK : x∈K
        · exact (indicator_of_mem (show x∈O from ⟨hK,hP⟩) _).symm
        · rw [indicator_of_notMem (fun h=>hK h.1),
            actualGraphFace_integrand_vanish_of_no_support F G q x (fun h=>hK (qS h))]
      · rw [indicator_of_notMem hP,indicator_of_notMem (fun h=>hP h.2)]
    rw [←integral_indicator mP,show μ=(volume : Measure SpaceModel).restrict O from rfl,
      ←integral_indicator mO,s]
  exact fold.trans Z.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFace_integral_restrict_if_zero_out
#print axioms EMClassification.Tod4.actualGraphFace_integrand_vanish_of_no_support
#print axioms EMClassification.Tod4.actualGraphFace_true_odd_weak_pass