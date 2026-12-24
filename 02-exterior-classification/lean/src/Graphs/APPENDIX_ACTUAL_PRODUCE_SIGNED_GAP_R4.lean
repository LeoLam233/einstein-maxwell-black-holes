import TOD4_GRAPH_APPENDIX_ACTUAL_CLIPPED_SCALED_QUOTIENT_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_SCALED_WEAK_GAP_R3
import TOD4_GRAPH_APPENDIX_SAME_SIGNED_GAP_OSCILLATION_R3

/-! The positive-gap coefficient record for the common Moser lemma
comes from the original inhomogeneous weak graph equation. Each
bounded source is bought at its correct factor r or r². -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_rescaled_gap_from_original_weak_source
    (A : SpaceModel→Ix3→Ix3→ℝ) (P c : SpaceModel→Ix3→ℝ) (Q w v : SpaceModel→ℝ)
    (z : SpaceModel) (r h σ c₀ M J₀ J₁ D₀ : ℝ)
    (hr : 0<r) (hr₁ : r≤1) (hσ : |σ|=1) (hc : 0≤J₁)
    (C : NNReal) (V : ℝ) (hv : LipschitzWith C v)
    (hV : ∀ y,v y∈Icc r V)
    (hMA : ∀ i j,Measurable (fun y=>A y i j))
    (hMP : ∀ i,Measurable (fun y=>P y i))
    (hMc : ∀ i,Measurable (fun y=>c y i)) (hMQ : Measurable Q)
    (hD : ∀ᵐ y ∂(volume : Measure SpaceModel),
      y∈closedBall (0:SpaceModel) (2*h) → ∀ i : Ix3,
        fderiv ℝ v y (horizonWrittenBasis i)=σ*r*fderiv ℝ w
          (actualGraphDilate z r y) (horizonWrittenBasis i))
    (hWeak : ∀ φ : SpaceModel→ℝ, ∀ C' : NNReal,LipschitzWith C' φ →
      tsupport φ⊆closedBall z (r*(2*h)) →
      (∫ x,actualGraphInhomogeneousIntegrand A P c Q w φ x)=0) :
    let T := actualGraphDilate z r
    (∀ᵐ y ∂ActualGraphOscMeasure h,∀ i j,|A (T y) i j|≤M) →
    (∀ᵐ y ∂ActualGraphOscMeasure h,∀ i,|P (T y) i|≤J₀) →
    (∀ᵐ y ∂ActualGraphOscMeasure h,∀ i,|c (T y) i|≤J₁) →
    (∀ᵐ y ∂ActualGraphOscMeasure h,|Q (T y)|≤D₀) →
    (∀ᵐ y ∂ActualGraphOscMeasure h,∀ a : SpaceModel,c₀*‖a‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A (T y) i j*a j)*a i) →
    Nonempty (ActualGraphPositiveGapData v h c₀ M J₀ J₁ D₀) := by
  intro T hA hP hC hQ hEll
  let B := fun y i=>σ*r*P (T y) i/v y
  let D := fun y=>σ*r^2*Q (T y)/v y
  have mT : Measurable T := (actualGraph_dilation_lipschitz z r hr).continuous.measurable
  have vM : Measurable v := hv.continuous.measurable
  refine ⟨{
    A := fun y=>A (T y)
    b := B
    c := fun y i=>r*c (T y) i
    d := D
    C := C
    V := V
    lip := hv
    range := fun y=>⟨hr.le.trans (hV y).1,(hV y).2⟩
    measureA := fun i j=>((hMA i j).comp mT).aestronglyMeasurable
    measureb := fun i=>((measurable_const.mul ((hMP i).comp mT)).div vM).aestronglyMeasurable
    measurec := fun i=>(measurable_const.mul ((hMc i).comp mT)).aestronglyMeasurable
    measured := ((measurable_const.mul (hMQ.comp mT)).div vM).aestronglyMeasurable
    boundA := hA
    boundb := ?_
    boundc := ?_
    boundd := ?_
    elliptic := hEll
    weak := ?_
  }⟩
  · filter_upwards [hP,hQ] with y hy q i
    exact (actualGraph_dilated_source_coefficient_price hr hr₁ (hV y).1 hσ (hy i) q).1
  · filter_upwards [hC] with y hy i
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (hy i) hr.le).trans
      ((mul_le_mul_of_nonneg_right hr₁ hc).trans_eq (one_mul _))
  · filter_upwards [hP,hQ] with y hy q
    exact (actualGraph_dilated_source_coefficient_price hr hr₁ (hV y).1 hσ (hy 0) q).2
  · intro f L hf _ hS
    have H := actualGraph_scaled_weak_same_signed_gap A P c Q w v z r (2*h) σ hr
      (fun y _=>hr.trans_le (hV y).1) hD hWeak f L hf hS
    exact le_of_eq H.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_rescaled_gap_from_original_weak_source
