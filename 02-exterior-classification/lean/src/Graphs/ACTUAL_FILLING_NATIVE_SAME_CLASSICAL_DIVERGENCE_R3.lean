import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_CORE_WEAK_DERIVATIVE_R2
import TOD4_GRAPH_ACTUAL_FILLING_COMPACT_PHYSICAL_DIVERGENCE_R2
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A classical representative of the actual weak solution
satisfies the original written pointwise divergence equation.
The original weak gradient is paired with the same compact
test derivative and no new local problem is solved. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFilling_native_weak_derivative_reads_same_smooth_AE
    (O : Opens SpaceModel) (u q g : SpaceModel→ℝ) (qC : ContDiffOn ℝ ∞ q O)
    (same : q=ᵐ[(volume : Measure SpaceModel).restrict O] u) (i : Ix3)
    (D : TestedWeakDerivative (volume : Measure SpaceModel) O (endUnitAxis i) u g) :
    ∀ φ,SmoothLocalTest O φ→
      (∫ x,φ x*g x)=(∫ x,φ x*chartDirectional (endUnitAxis i) q x) := by
  intro φ T
  have h := D φ T
  have H := actualFilling_native_local_smooth_weak_derivative O q qC (endUnitAxis i) φ T
  rw [h,H]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' O.isOpen.measurableSet).mp same] with y hy
  by_cases Y : y∈O
  · rw [hy Y]
  · have z : chartDirectional (endUnitAxis i) φ y=0 := image_eq_zero_of_notMem_tsupport
      (fun h=>Y ((T.directional (endUnitAxis i)).2.2 h))
    rw [z,zero_mul,zero_mul]

theorem actualFilling_native_smooth_representative_has_same_classical_divergence
    (O : Opens SpaceModel) (a : Ix3→Ix3→SpaceModel→ℝ)
    (aC : ∀ i j,ContDiffOn ℝ ∞ (a i j) O)
    (u q f : SpaceModel→ℝ) (G : Ix3→SpaceModel→ℝ)
    (qC : ContDiffOn ℝ ∞ q O) (fC : ContinuousOn f O)
    (same : q=ᵐ[(volume : Measure SpaceModel).restrict O] u)
    (D : ∀ j,TestedWeakDerivative (volume : Measure SpaceModel) O (endUnitAxis j) u (G j))
    (gI : ∀ j,LocallyIntegrableOn (G j) O volume)
    (weak : ∀ φ,SmoothLocalTest O φ→
      (∫ y,∑ j : Ix3,∑ i : Ix3,(a i j y*chartDirectional (endUnitAxis i) φ y)*G j y)=
        -(∫ y,φ y*f y)) :
    ∀ x∈O,∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i)
      (fun y=>a i j y*chartDirectional (endUnitAxis j) q y) x=f x := by
  let J := fun (i j : Ix3) y=>a i j y*chartDirectional (endUnitAxis j) q y
  let Q := fun x=>∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i) (J i j) x
  have jC (i j : Ix3) : ContDiffOn ℝ ∞ (J i j) O :=
    (aC i j).mul ((qC.fderiv_of_isOpen O.isOpen (m:=∞) (by simp)).clm_apply contDiffOn_const)
  have dC (i j : Ix3) : ContinuousOn (chartDirectional (endUnitAxis i) (J i j)) O :=
    ((jC i j).fderiv_of_isOpen O.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const
  have qCC : ContinuousOn Q O := continuousOn_finsetSum _ (fun i _=> continuousOn_finsetSum _ (fun j _=>dC i j))
  have QI := qCC.locallyIntegrableOn (μ:=volume) O.isOpen.measurableSet
  have fI := fC.locallyIntegrableOn (μ:=volume) O.isOpen.measurableSet
  have EI : LocallyIntegrableOn (fun x=>Q x-f x) O volume := QI.sub fI
  have t (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ) :
      (∫ x,φ x*(Q x-f x))=0 := by
    let P := fun (i j : Ix3) y=>a i j y*chartDirectional (endUnitAxis i) φ y
    have Ptest (i j : Ix3) : SmoothLocalTest O (P i j) := by
      have z := actualFilling_written_local_current_compact_cutoff O
        (chartDirectional (endUnitAxis i) φ) (a i) (T.directional (endUnitAxis i)) (aC i) j
      have E : chartDirectional (endUnitAxis i) φ*a i j=P i j := by
        funext y
        change chartDirectional (endUnitAxis i) φ y*a i j y=a i j y*chartDirectional (endUnitAxis i) φ y
        exact mul_comm _ _
      exact E ▸ z
    have IP (i j : Ix3) : Integrable (fun y=>P i j y*G j y) volume := (Ptest i j).integrable_mul (gI j)
    have IQ (i j : Ix3) : Integrable (fun y=>φ y*chartDirectional (endUnitAxis i) (J i j) y) volume :=
      T.integrable_mul ((dC i j).locallyIntegrableOn (μ:=volume) O.isOpen.measurableSet)
    have L (i j : Ix3) :
        (∫ y,φ y*chartDirectional (endUnitAxis i) (J i j) y)= -(∫ y,P i j y*G j y) := by
      have h := actualFilling_native_local_smooth_weak_derivative O (J i j) (jC i j) (endUnitAxis i) φ T
      rw [h,actualFilling_native_weak_derivative_reads_same_smooth_AE O u q (G j) qC same j (D j)
        (P i j) (Ptest i j)]
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall (fun y=>?_)
      change chartDirectional (endUnitAxis i) φ y*(a i j y*chartDirectional (endUnitAxis j) q y)=
        (a i j y*chartDirectional (endUnitAxis i) φ y)*chartDirectional (endUnitAxis j) q y
      ring
    have W := weak φ T
    change (∫ y,∑ j : Ix3,∑ i : Ix3,P i j y*G j y)=-(∫ y,φ y*f y) at W
    have swap (y : SpaceModel) : (∑ j : Ix3,∑ i : Ix3,P i j y*G j y)=
        ∑ i : Ix3,∑ j : Ix3,P i j y*G j y := by rw [Finset.sum_comm]
    simp_rw [swap] at W
    have EqQ :
        (∫ y,φ y*Q y)=∑ i : Ix3,∑ j : Ix3,∫ y,φ y*chartDirectional (endUnitAxis i) (J i j) y := by
      simp only [Q,Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>IQ i j))]
      exact Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun j _=>IQ i j))
    have EqP :
        (∫ y,∑ i : Ix3,∑ j : Ix3,P i j y*G j y) = ∑ i : Ix3,∑ j : Ix3,∫ y,P i j y*G j y := by
      rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>IP i j))]
      exact Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun j _=>IP i j))
    rw [EqP] at W
    simp_rw [mul_sub]
    rw [integral_sub (T.integrable_mul QI) (T.integrable_mul fI),EqQ]
    simp only [L,Finset.sum_neg_distrib,W,neg_neg,sub_self]
  have h : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈O→Q y-f y=0 :=
    O.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero EI (fun φ C K S=>by
      simpa only [smul_eq_mul] using t φ ⟨C,K,S⟩)
  have E : (fun y=>Q y-f y)=ᵐ[(volume : Measure SpaceModel).restrict O] (fun _=>0) :=
    (ae_restrict_iff' O.isOpen.measurableSet).mpr h
  intro y hy
  exact sub_eq_zero.mp (MeasureTheory.Measure.eqOn_open_of_ae_eq E O.isOpen (qCC.sub fC) continuousOn_const hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_weak_derivative_reads_same_smooth_AE
#print axioms EMClassification.Tod4.actualFilling_native_smooth_representative_has_same_classical_divergence