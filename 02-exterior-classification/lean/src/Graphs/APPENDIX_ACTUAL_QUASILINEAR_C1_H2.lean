import TOD4_GRAPH_APPENDIX_ACTUAL_PHYSICAL_LINEAR_QUOTIENT_PRODUCER
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_ROUGH_WEAK_INPUT_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_H2_PHYSICAL_LINEAR_FAMILY_R2

/-! Original Appendix local C¹,α and H² for a genuine Lipschitz solution
with its full compact jet segments. The original flux/source
remain in the statement; no linearized weak equation is assumed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_quasilinear_local_C1_and_H2
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (z : SpaceModel) (R d ell0 : ℝ) (hR : 0<R) (hr : R≤1) (hD : 3*R<d) (he : 0<ell0)
    (K : Set ActualGraphFullJet) (hK : IsCompact K)
    (hf : ∀ i a,a∈K→DifferentiableAt ℝ (F i) a) (hfD : ∀ i,ContinuousOn (fderiv ℝ (F i)) K)
    (hg : ∀ a,a∈K→DifferentiableAt ℝ G a) (hgD : ContinuousOn (fderiv ℝ G) K)
    (ell : ∀ a∈K,∀ v : SpaceModel,ell0*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F i) a (0,0,endUnitAxis j)*v j)*v i)
    (seg : ∀ k : Ix3,∀ h : ℝ,0 < |h|→|h|<R→
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R) →
        ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u (endUnitAxis k) h x t∈K)
    (hF : ∀ i,IntegrableOn (fun x=>F i (actualGraphFullJetDisplay u x)) (closedBall z d) volume)
    (hG : IntegrableOn (fun x=>G (actualGraphFullJetDisplay u x)) (closedBall z d) volume)
    (weak : ∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ → tsupport φ⊆ball z d →
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) φ x)=0) :
    (∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∃ V : SpaceModel→Ix3→ℝ,
      (∀ x∈ball z (R/2),HasFDerivAt u (actualGraphDerivativeAssemble V x) x) ∧
      ∀ x∈ball z (R/2),∀ y∈ball z (R/2),∀ i : Ix3,|V x i-V y i|≤C*(dist x y)^α) ∧
    (let Ω : Opens SpaceModel := ⟨ball z (R/8),isOpen_ball⟩
     let μ := (volume : Measure SpaceModel).restrict Ω
     ∃ E≥0,∃ W : Ix3→Ix3→Lp ℝ 2 μ,
      (∀ i j,‖W i j‖≤Real.sqrt E) ∧
      ∀ i j φ,SmoothLocalTest Ω φ→
        (∫ x,φ x*W i j x ∂μ)=-(∫ x,chartDirectional (endUnitAxis i) φ x*
          fderiv ℝ u x (endUnitAxis j))) := by
  let U := closedBall z (3*R)
  let W := closedBall z (2*R)
  have inc : W⊆U := closedBall_subset_closedBall (by linarith only [hR])
  have hShift (i : Ix3) (h : ℝ) (_h₀ : 0 < |h|) (hr₁ : |h|<R) (x : SpaceModel) (hx : x∈W) :
      x+h • endUnitAxis i∈U := by
    have a (j : Ix3) : ‖endUnitAxis j‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
    have hX : ‖x-z‖≤2*R := by simpa only [W,mem_closedBall,dist_eq_norm] using hx
    change x+h • endUnitAxis i∈closedBall z (3*R)
    rw [mem_closedBall,dist_eq_norm,
      show x+h • endUnitAxis i-z=(x-z)+h • endUnitAxis i by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,a i,mul_one]
    linarith only [hX,hr₁]
  have i := actualGraph_compact_weak_rough_input
    (fun x i=>F i (actualGraphFullJetDisplay u x)) (fun x=>G (actualGraphFullJetDisplay u x))
    z (3*R) d hD hF hG weak
  obtain ⟨B,hB,p⟩ := actualGraph_same_source_produces_uniform_linear_quotients
    F G K hK ell0 hf hfD hg hgD ell u L hu U W inc R hShift seg i
  exact ⟨actualGraph_same_C1_from_physical_linear_family u L hu z R ell0 B R hR hr he hB hR p,
    actualGraph_same_H2_from_physical_linear_family u L hu z R ell0 B R hR hr he hB hR p⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_quasilinear_local_C1_and_H2
