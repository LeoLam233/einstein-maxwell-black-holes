import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ENERGY_DENSITY_INTEGRAL_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_NORMALIZED_CORE_TEST_ENERGY_R3

/-! For one fixed compact test in a physical reference chart, the
global smooth-core energy is exactly the written energy with its
fixed volume density. The test and the height are the actual
functions on the same filling. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] [Fintype ι]

set_option maxHeartbeats 1600000 in
theorem actualFilling_native_smooth_core_energy_is_exact_written_integral
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ x,H.chart x=A.chart x)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (p : ι→B) (β : ι→B→ℝ) (βS : ∀ k,tsupport (β k)⊆(A.chart (p k)).source)
    (one : ∀ x,∑ k,(β k x)^2=1)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u)
    (q : B) (hq : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart q) (A.chart q).source)
    (O : Opens SpaceModel) (Ot : (O:Set SpaceModel)⊆(A.chart q).target)
    (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ) (w : B→ℝ)
    (active : ∀ k,tsupport (β k)⊆S k)
    (same : ∀ x k,x∈S k→a x k=w x • ((H.metric (p k) (A.chart (p k) x))⁻¹))
    (c : Ix3→Ix3→SpaceModel→ℝ) (cC : ∀ i j,ContDiffOn ℝ ∞ (c i j) O)
    (sameC : ∀ y∈O,∀ i j,
      c i j y=actualHorizontalChartDensity (A.metric q) y*w ((A.chart q).symm y)*
        ((H.metric q y)⁻¹) i j) :
    let e := fun k=>A.chart (p k)
    let v := actualFillingSubtractPhysicalMean A.volume (actualFillingZeroLift (A.chart q) φ)
    (∫ x,inner ℝ (actualFillingBlockOperator (actualFillingChartBlock S a κ x)
      (actualFillingWeightedGradient e β u x)) (actualFillingWeightedGradient e β v x) ∂A.volume)=
      ∫ y,∑ i : Ix3,∑ j : Ix3,
        (c i j y*chartDirectional (endUnitAxis j) (u∘(A.chart q).symm) y)*
          chartDirectional (endUnitAxis i) φ y := by
  classical
  intro e v
  let qE := A.chart q
  let Z := actualFillingZeroLift qE φ
  let ρ := actualHorizontalChartDensity (A.metric q)
  let du := fun j=>chartDirectional (endUnitAxis j) (u∘qE.symm)
  let dφ := fun i=>chartDirectional (endUnitAxis i) φ
  let F := fun y=>∑ i : Ix3,∑ j : Ix3,(c i j y*du j y)*dφ i y
  let W := fun x=>inner ℝ (actualFillingBlockOperator (actualFillingChartBlock S a κ x)
      (actualFillingWeightedGradient e β u x)) (actualFillingWeightedGradient e β v x)
  have V := actualFilling_chart_smooth_zero_lift qE hq φ T.1 T.2.1 (T.2.2.trans Ot)
  have duC (j : Ix3) : ContDiffOn ℝ ∞ (du j) O :=
    (((actualFilling_written_scalar_smooth_on_same_chart qE (he q) u U).fderiv_of_isOpen
      qE.open_target (m:=∞) (by simp)).clm_apply contDiffOn_const).mono Ot
  have FS : SmoothLocalTest O F :=
    (actualFilling_written_energy_test_compact_and_smooth O φ T
      (fun i j y=>c i j y*du j y) (fun i j=>(cC i j).mul (duC j))).1
  have dA (x : B) (h : x∈qE.source) (j : Ix3) :
      actualFillingChartGradient qE u x j=du j (qE x) := by
    unfold actualFillingChartGradient
    rw [ite_eq_left h]
  have E (x : B) (hx : x∈qE.source) :
      W x=w x*∑ i : Ix3,∑ j : Ix3,((H.metric q (qE x))⁻¹) i j*
        du j (qE x)*dφ i (qE x) := by
    have aE := actualFilling_native_normalized_test_same_physical_local_energy A.volume H
      (fun b=>by simpa only [HC] using he b) p β
      (fun k=>by simpa only [HC] using βS k) u U q φ
      (by simpa only [HC] using V.1) x (by simpa only [HC] using hx)
      S a κ (w x) active (fun k hk=>by simpa only [HC] using same x k hk) (one x)
    dsimp only at aE
    have hG (j : Ix3) : actualFillingChartGradient (A.chart q) u x j=du j (qE x) := dA x hx j
    simpa only [HC,W,e,v,qE,dφ,hG] using aE
  change (∫ x,W x ∂A.volume)=∫ y,F y
  apply actualFilling_true_local_energy_integral_same_density A q O Ot F FS W
  · intro x hx
    change W x=F (qE x)/ρ (qE x)
    have hρ : ρ (qE x)≠0 := (Real.sqrt_pos.mpr (A.metricPositive q _ (qE.map_source hx))).ne'
    rw [E x hx]
    by_cases h : qE x∈O
    · apply (eq_div_iff hρ).mpr
      change (w x * ∑ i : Ix3,∑ j : Ix3,((H.metric q (qE x))⁻¹) i j*
        du j (qE x)*dφ i (qE x))*ρ (qE x) = _
      rw [mul_comm _ (ρ (qE x)),←mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [sameC _ h i j,qE.left_inv hx]
      ring
    · have dz (i : Ix3) : dφ i (qE x)=0 := image_eq_zero_of_notMem_tsupport
        (fun hy=>h ((T.directional (endUnitAxis i)).2.2 hy))
      simp only [F,dz,mul_zero,Finset.sum_const_zero,zero_div]
  · intro x hx
    have h0 : x∉tsupport Z := by
      intro xZ
      obtain ⟨y,hy,rfl⟩ := V.2.1 xZ
      exact hx (qE.map_target (Ot (T.2.2 hy)))
    have wz := actualFilling_native_test_gradient_zero_off_physical_support A.volume e
      (fun k=>he (p k)) β Z V.1 x h0
    change inner ℝ _ (actualFillingWeightedGradient e β v x)=0
    rw [wz,inner_zero_right]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_smooth_core_energy_is_exact_written_integral