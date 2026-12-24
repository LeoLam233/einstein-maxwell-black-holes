import TOD4_GRAPH_APPENDIX_ACTUAL_DILATION_SOURCE_R4
import TOD6_HORIZON_WEAK_SOURCE_RESTRICTED_BALL
import TOD6_HORIZON_MOSER_ACTUAL_LOG_VECTOR_TEST_R3

/-! Change the actual weak test and its support by the same spatial
dilation. The orientation sign and the zeroth-order source are
not dropped when passing from the quotient to either gap. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

def actualGraphInhomogeneousIntegrand
    (A : SpaceModel→Ix3→Ix3→ℝ) (P c : SpaceModel→Ix3→ℝ)
    (Q w ψ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  (∑ i : Ix3,((∑ j : Ix3,A x i j*fderiv ℝ w x (horizonWrittenBasis j))+P x i)*
    fderiv ℝ ψ x (horizonWrittenBasis i))+
  ((∑ i : Ix3,c x i*fderiv ℝ w x (horizonWrittenBasis i))+Q x)*ψ x

theorem actualGraph_undilated_test_lipschitz
    (z : SpaceModel) (r : ℝ) (hr : 0<r)
    (ψ : SpaceModel→ℝ) {C : NNReal} (hψ : LipschitzWith C ψ) :
    LipschitzWith (C*⟨r⁻¹,inv_nonneg.mpr hr.le⟩) (ψ ∘ actualGraphUndilate z r) := by
  apply hψ.comp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,actualGraphUndilate,actualGraphUndilate,←smul_sub,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos hr]
  rw [show (x-z)-(y-z)=x-y by abel]
  exact le_rfl

theorem actualGraph_undilated_test_support
    (z : SpaceModel) {r t : ℝ} (hr : 0<r)
    (ψ : SpaceModel→ℝ) (hS : tsupport ψ⊆closedBall (0:SpaceModel) t) :
    tsupport (ψ ∘ actualGraphUndilate z r)⊆closedBall z (r*t) := by
  have c : Continuous (actualGraphUndilate z r) := by
    unfold actualGraphUndilate
    exact (continuous_id.sub (continuous_const : Continuous (fun _ : SpaceModel=>z))).const_smul r⁻¹
  have D : tsupport (ψ ∘ actualGraphUndilate z r)⊆actualGraphUndilate z r ⁻¹' tsupport ψ := by
    apply closure_minimal _ (isClosed_closure.preimage c)
    intro x hx
    exact subset_tsupport ψ hx
  intro x hx
  have H : ‖actualGraphUndilate z r x‖≤t := by
    simpa only [mem_closedBall,dist_zero_right] using hS (D hx)
  rw [mem_closedBall,dist_eq_norm]
  have I : x-z=r • actualGraphUndilate z r x := by
    rw [actualGraphUndilate,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [I,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left H hr.le

set_option maxHeartbeats 1400000 in
theorem actualGraph_scaled_weak_same_signed_gap
    (A : SpaceModel→Ix3→Ix3→ℝ) (P c : SpaceModel→Ix3→ℝ)
    (Q w v : SpaceModel→ℝ) (z : SpaceModel) (r t σ : ℝ) (hr : 0<r)
    (hV : ∀ y∈closedBall (0:SpaceModel) t,0<v y)
    (hD : ∀ᵐ y ∂(volume : Measure SpaceModel),
      y∈closedBall (0:SpaceModel) t → ∀ i : Ix3,
        fderiv ℝ v y (horizonWrittenBasis i)=σ*r*fderiv ℝ w
          (actualGraphDilate z r y) (horizonWrittenBasis i))
    (hWeak : ∀ φ : SpaceModel→ℝ, ∀ C : NNReal,LipschitzWith C φ →
      tsupport φ⊆closedBall z (r*t) → (∫ x,actualGraphInhomogeneousIntegrand A P c Q w φ x)=0) :
    let J := actualGraphDilate z r
    let A' := fun y=>A (J y)
    let b' := fun y i=>σ*r*P (J y) i/v y
    let c' := fun y i=>r*c (J y) i
    let d' := fun y=>σ*r^2*Q (J y)/v y
    ∀ (ψ : SpaceModel→ℝ) (C : NNReal),LipschitzWith C ψ →
      tsupport ψ⊆closedBall (0:SpaceModel) t →
      (∫ y,actualGraphInhomogeneousIntegrand A' (fun y i=>b' y i*v y) c' (fun y=>d' y*v y) v ψ y)=0 := by
  intro J A' b' c' d' ψ C hψ hSupp
  let K := closedBall (0:SpaceModel) t
  let φ := ψ ∘ actualGraphUndilate z r
  let Old := actualGraphInhomogeneousIntegrand A P c Q w φ
  let New := actualGraphInhomogeneousIntegrand A' (fun y i=>b' y i*v y) c' (fun y=>d' y*v y) v ψ
  have hφ := actualGraph_undilated_test_lipschitz z r hr ψ hψ
  have hS := actualGraph_undilated_test_support z hr ψ hSupp
  have hOld : (∫ y,Old y)=0 := hWeak φ _ hφ hS
  have comp (y : SpaceModel) : φ (J y)=ψ y := by
    change ψ (actualGraphUndilate z r (actualGraphDilate z r y))=ψ y
    rw [actualGraph_dilation_undilation z hr.ne']
  have Dψ (y : SpaceModel) (h : DifferentiableAt ℝ ψ y) (i : Ix3) :
      fderiv ℝ φ (J y) (horizonWrittenBasis i)=fderiv ℝ ψ y (horizonWrittenBasis i)/r :=
    actualGraph_dilated_test_derivative z y hr.ne' ψ h _
  have hEq : New =ᵐ[(volume : Measure SpaceModel)] fun y=>σ*r^2*Old (J y) := by
    filter_upwards [hD,hψ.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with y hy hy'
    by_cases k : y∈K
    · unfold New Old actualGraphInhomogeneousIntegrand
      simp only [A',b',c',d',hy k,Dψ y hy',comp y]
      exact actualGraph_dilated_weak_source_pointwise (A (J y)) (P (J y)) (c (J y)) _ _
        (Q (J y)) (ψ y) r σ (v y) hr.ne' (hV y k).ne'
    · have hΨ : ψ y=0 := image_eq_zero_of_notMem_tsupport (fun h=>k (hSupp h))
      have hΨ₁ : fderiv ℝ ψ y=0 := image_eq_zero_of_notMem_tsupport
        (fun h=>k (hSupp (tsupport_fderiv_subset ℝ h)))
      unfold New Old actualGraphInhomogeneousIntegrand
      simp only [comp y,hΨ,Dψ y hy',hΨ₁,_root_.zero_apply,zero_div,mul_zero,
        Finset.sum_const_zero,add_zero]
  change (∫ y,New y)=0
  rw [integral_congr_ae hEq,integral_const_mul]
  change σ*r^2*(∫ y,Old (actualGraphDilate z r y))=0
  rw [actualGraph_dilation_volume_exact z hr Old,hOld,mul_zero,mul_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_undilated_test_lipschitz
#print axioms EMClassification.Tod4.actualGraph_undilated_test_support
#print axioms EMClassification.Tod4.actualGraph_scaled_weak_same_signed_gap