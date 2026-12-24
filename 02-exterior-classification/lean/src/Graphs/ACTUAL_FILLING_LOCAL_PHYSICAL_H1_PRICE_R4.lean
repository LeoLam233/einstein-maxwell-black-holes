import TOD4_GRAPH_ACTUAL_FILLING_WRITE_COMPACT_PHYSICAL_CORE
import TOD4_GRAPH_ACTUAL_FILLING_LOCALIZED_CORE_GRADIENT_R7

/-! Uniform true H¹ price for the written heights of the same
native smooth core. The compact chart density, cutoff derivative
and integration are all physical. Constants are selected before
the height, as required for a common finite mesh. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

theorem actualFilling_physical_common_localized_core_gradient_integral
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (βC : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source)
    (k : ι) (i : Ix3) (K : Set B)
    (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart (p k)).source)
    (KK : tsupport (β k)⊆K) :
    ∃ m>0,∃ c≥0,∀ u : B→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ u →
      let v := actualFillingWriteCompactChart (A.chart (p k)) (β k*u)
      let W := actualFillingWeightedGradient (fun j=>A.chart (p j)) β u
      m*(∫ y,(chartDirectional (endUnitAxis i) v y)^2) ≤
        2*(∫ x,‖W x‖^2 ∂A.volume)+2*c^2*(∫ x,(u x)^2 ∂A.volume) := by
  classical
  let e := A.chart (p k)
  let T := e '' K
  let μ := A.volume
  let ν : Measure SpaceModel := volume
  let a := endUnitAxis i
  let ψ := β k ∘ e.symm
  let dψ := chartDirectional a ψ
  have kt : T⊆e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (Ks hx)
  have tc : IsCompact T := Kc.image_of_continuousOn (e.continuousOn.mono Ks)
  have tm := tc.isClosed.measurableSet
  have ψS := actualFilling_written_scalar_smooth_on_same_chart e (he k) (β k) (βC k)
  have dC : ContinuousOn dψ T :=
    (((ψS.fderiv_of_isOpen e.open_target (m:=0) (by simp)).continuousOn.clm_apply
      continuousOn_const)).mono kt
  obtain ⟨c₀,cB⟩ := tc.exists_bound_of_continuousOn dC
  let c := max c₀ 0
  have c0 : 0≤c := le_max_right _ _
  obtain ⟨m,m0,_,_,den⟩ := actualGraph_physical_chart_compact_density_price A (p k) K Kc Kn Ks
  refine ⟨m,m0,c,c0,?_⟩
  intro u uS v W
  let f := β k*u
  have fS : ContMDiff CutModel 𝓘(ℝ) ∞ f := (βC k).mul uS
  have fK : tsupport f⊆K := tsupport_mul_subset_left.trans KK
  have fC : HasCompactSupport f := Kc.of_isClosed_subset (isClosed_tsupport _) fK
  let D := chartDirectional a v
  have vR := actualFilling_written_compact_chart_same_smooth e (he k) f fS fC (fK.trans Ks)
  have DS : tsupport D⊆T := (tsupport_fderiv_apply_subset ℝ a).trans (vR.2.2.1.trans (image_mono fK))
  have DC : Continuous D := (vR.1.fderiv_right (m:=0) (by simp)).continuous.clm_apply continuous_const
  have uW := actualFilling_written_scalar_smooth_on_same_chart e (he k) u uS
  have WC : Continuous W := actualFilling_same_weightedGradient_continuous
    (fun j=>A.chart (p j)) he β (fun j=>(βC j).continuous) βS u uS
  let G := fun y=>‖W (e.symm y)‖^2
  let U := fun y=>(u (e.symm y))^2
  have GC : ContinuousOn G T := ((WC.norm.comp_continuousOn e.continuousOn_symm).mono kt).pow _
  have UC : ContinuousOn U T := ((uS.continuous.comp_continuousOn e.continuousOn_symm).mono kt).pow _
  have gI : IntegrableOn G T ν := GC.integrableOn_compact tc
  have uI : IntegrableOn U T ν := UC.integrableOn_compact tc
  have Dbound (y : SpaceModel) (hy : y∈T) : D y^2 ≤ 2*G y+2*c^2*U y := by
    let x := e.symm y
    have hyt := kt hy
    have xs := e.map_target hyt
    have R : e x=y := e.right_inv hyt
    have px := (ψS.contDiffAt (e.open_target.mem_nhds hyt)).differentiableAt (by simp)
    have ux := (uW.contDiffAt (e.open_target.mem_nhds hyt)).differentiableAt (by simp)
    have cb : |dψ y|≤c := (by simpa only [Real.norm_eq_abs] using cB y hy : |dψ y|≤c₀).trans (le_max_left _ _)
    have Q := actualFilling_localized_core_gradient_squared_price (fun j=>A.chart (p j)) β u k i x xs
      (R.symm ▸ px) (R.symm ▸ ux) c (R.symm ▸ cb)
    have J := actualFilling_written_compact_chart_same_derivative e (he k) f fS fC (fK.trans Ks) y hyt a
    change D y=chartDirectional a (f ∘ e.symm) y at J
    rw [J]
    change (chartDirectional a (f ∘ e.symm) (e x))^2≤2*G y+2*c^2*U y at Q
    rwa [R] at Q
  have Pay := setIntegral_mono_on (DC.pow 2 |>.continuousOn.integrableOn_compact tc)
    ((gI.const_mul 2).add (uI.const_mul (2*c^2))) tm Dbound
  change (∫ x in T,D x^2 ∂ν)≤(∫ x in T,2*G x+2*c^2*U x ∂ν) at Pay
  rw [integral_add (gI.const_mul 2) (uI.const_mul (2*c^2)),
    integral_const_mul,integral_const_mul] at Pay
  have E : (∫ y,D y^2 ∂ν)=∫ y in T,D y^2 ∂ν := by
    rw [←integral_indicator tm]
    apply integral_congr_ae
    refine Eventually.of_forall (fun y=>?_)
    by_cases h : y∈T
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      change D y^2=0
      rw [image_eq_zero_of_notMem_tsupport (fun z=>h (DS z)),zero_pow (by decide : (2:ℕ)≠0)]
  have Gb := (den (fun x=>‖W x‖) WC.norm).1
  have Ub := (den u uS.continuous).1
  have GI : Integrable (fun x=>‖W x‖^2) μ := (WC.norm.pow 2).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have UI : Integrable (fun x=>(u x)^2) μ := (uS.continuous.pow 2).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have GA : m*(∫ y in T,G y ∂ν)≤(∫ x,‖W x‖^2 ∂μ) :=
    Gb.trans (setIntegral_le_integral GI (Eventually.of_forall (fun _=>sq_nonneg _)))
  have UA : m*(∫ y in T,U y ∂ν)≤(∫ x,(u x)^2 ∂μ) :=
    Ub.trans (setIntegral_le_integral UI (Eventually.of_forall (fun _=>sq_nonneg _)))
  change m*(∫ y,D y^2 ∂ν) ≤ _
  rw [E]
  refine (mul_le_mul_of_nonneg_left Pay m0.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left GA (by norm_num : (0:ℝ)≤2),
    mul_le_mul_of_nonneg_left UA (by positivity : 0≤2*c^2)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_common_localized_core_gradient_integral