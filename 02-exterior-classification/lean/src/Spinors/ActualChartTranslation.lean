import integration_tod3.SpinActualDifferenceAdjoint
import integration_tod3.SpinActualWeakDivergenceLocalization

/-! Translation of an actual physical chart, not a change of field.
The original product Lebesgue volume, smooth compact tests, and
every original coordinate derivative are transported together. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness TopologicalSpace
open scoped ContDiff ENNReal BigOperators
noncomputable section

def translatedCubeOpen (Ω : Opens CubePoint) (a : CubePoint) : Opens CubePoint :=
  ⟨(fun x : CubePoint=>x+a) ⁻¹' (Ω : Set CubePoint),Ω.isOpen.preimage (continuous_id.add continuous_const)⟩

theorem actualCubeTranslate_measurePreserving (a : CubePoint) :
    MeasurePreserving (fun x : CubePoint=>x+a) cubeLebesgue cubeLebesgue := by
  exact measurePreserving_add_right cubeLebesgue a

theorem actualCubeTranslate_restricted_measurePreserving (Ω : Opens CubePoint) (a : CubePoint) :
    MeasurePreserving (fun x : CubePoint=>x+a) (cubeLebesgue.restrict (translatedCubeOpen Ω a))
      (cubeLebesgue.restrict Ω) := by
  let T := fun x : CubePoint=>x+a
  have P := actualCubeTranslate_measurePreserving a
  refine ⟨P.measurable,?_⟩
  ext s hs
  change Measure.map T (cubeLebesgue.restrict (T ⁻¹' Ω)) s=(cubeLebesgue.restrict Ω) s
  rw [Measure.map_apply P.measurable hs,Measure.restrict_apply (P.measurable hs),
    Measure.restrict_apply hs,←Set.preimage_inter]
  exact (Measure.map_apply P.measurable (hs.inter Ω.isOpen.measurableSet)).symm.trans
    (congrArg (fun m : Measure CubePoint=>m (s∩Ω)) P.map_eq)

theorem actualCube_local_test_untranslate {Ω : Opens CubePoint} (a : CubePoint) (p : CubePoint→ℝ)
    (hp : SmoothLocalTest (translatedCubeOpen Ω a) p) :
    SmoothLocalTest Ω (fun y=>p (y-a)) := by
  let R := fun y : CubePoint=>y-a
  let T := fun x : CubePoint=>x+a
  have RS : ContDiff ℝ ∞ R := contDiff_id.sub contDiff_const
  have TC : Continuous T := continuous_id.add continuous_const
  have k := hp.2.1.isCompact.image TC
  have s : tsupport (p ∘ R)⊆T '' tsupport p := by
    apply closure_minimal _ k.isClosed
    intro y hy
    exact ⟨R y,subset_tsupport p hy,sub_add_cancel y a⟩
  have t : T '' tsupport p⊆Ω := by
    rintro _ ⟨x,hx,rfl⟩
    exact hp.2.2 hx
  exact ⟨hp.1.comp RS,k.of_isClosed_subset (isClosed_tsupport _) s,s.trans t⟩

theorem actualCube_translate_fderiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CubePoint→F) (hf : ContDiff ℝ ∞ f) (a x : CubePoint) :
    fderiv ℝ (fun y=>f (y+a)) x=fderiv ℝ f (x+a) := by
  have H := (hf.differentiable (by simp) (x+a)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const a)
  have J := H.fderiv
  change fderiv ℝ (fun y=>f (y+a)) x=(fderiv ℝ f (x+a)).comp (ContinuousLinearMap.id ℝ CubePoint) at J
  rw [ContinuousLinearMap.comp_id] at J
  exact J

theorem actualCube_translate_directional (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f)
    (a x v : CubePoint) :
    chartDirectional v (fun y=>f (y+a)) x=chartDirectional v f (x+a) :=
  congrArg (fun L : CubePoint→L[ℝ] ℝ=>L v) (actualCube_translate_fderiv f hf a x)

theorem actualCube_untranslate_directional_read (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (a x v : CubePoint) :
    chartDirectional v (fun y=>p (y-a)) (x+a)=chartDirectional v p x := by
  simpa only [←sub_eq_add_neg,add_sub_cancel_right] using
    actualCube_translate_directional p hp (-a) (x+a) v

theorem actualCube_translated_divergence_read
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (a : CubePoint) (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (x : CubePoint) :
    chartDivergenceScalar (fun i j y=>A i j (y+a)) p x=
      chartDivergenceScalar A (fun y=>p (y-a)) (x+a) := by
  let q := fun y=>p (y-a)
  have hq : ContDiff ℝ ∞ q := hp.comp (contDiff_id.sub contDiff_const)
  unfold chartDivergenceScalar
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let r := fun y=>A i j y*chartDirectional (cubeCoordinate j) q y
  have rC := (hA i j).mul (smooth_chartDirectional hq (cubeCoordinate j))
  have E : (fun y=>A i j (y+a)*chartDirectional (cubeCoordinate j) p y)=fun y=>r (y+a) := by
    funext y
    exact congrArg (A i j (y+a)*·) (actualCube_untranslate_directional_read p hp a y _).symm
  rw [E]
  exact actualCube_translate_directional r rC a x _

theorem actualCube_translated_weak_divergence
    (Ω : Opens CubePoint) (a : CubePoint)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (u f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (E : weakChartDivergenceEquation cubeLebesgue Ω A u f F) :
    weakChartDivergenceEquation cubeLebesgue (translatedCubeOpen Ω a)
      (fun i j x=>A i j (x+a)) (fun x=>u (x+a)) (fun x=>f (x+a)) (fun i x=>F i (x+a)) := by
  intro p hp
  let q := fun y=>p (y-a)
  have hq := actualCube_local_test_untranslate a p hp
  have H := E q hq
  have P (x : CubePoint) :
      firstOrderTestLoad (fun y=>f (y+a)) (fun i y=>F i (y+a)) p x=
        firstOrderTestLoad f F q (x+a) := by
    unfold firstOrderTestLoad q
    rw [add_sub_cancel_right]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>congrArg (·*F i (x+a))
      (actualCube_untranslate_directional_read p hp.1 a x _).symm)
  simp_rw [actualCube_translated_divergence_read A hA a p hp.1,P]
  change (∫ x,chartDivergenceScalar A q (x+a)*u (x+a) ∂cubeLebesgue)=
    (∫ x,firstOrderTestLoad f F q (x+a) ∂cubeLebesgue)
  rw [integral_add_right_eq_self (μ:=cubeLebesgue) (fun y=>chartDivergenceScalar A q y*u y) a,
    integral_add_right_eq_self (μ:=cubeLebesgue) (firstOrderTestLoad f F q) a]
  exact H

#print axioms actualCubeTranslate_restricted_measurePreserving
#print axioms actualCube_translated_weak_divergence
end
end EMClassification.Tod3.SpinWeak
