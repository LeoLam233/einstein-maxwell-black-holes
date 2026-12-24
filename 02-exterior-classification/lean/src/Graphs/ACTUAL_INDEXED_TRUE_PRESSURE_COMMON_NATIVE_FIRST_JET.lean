import TOD4_GRAPH_ACTUAL_FAMILY_PHYSICAL_LINEAR_QUOTIENT_PRODUCER
import TOD4_GRAPH_ACTUAL_INDEXED_UNIFORM_FIRST_JET_FROM_TRUE_QUOTIENTS
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_ROUGH_WEAK_INPUT_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- On every actual annulus of one family, the same weak maximal pressure
has a common first-jet Hölder price. The assumptions are only Lipschitz
heights and physical pressure derivative/ellipticity prices on the same
first-jet chords, independently of any height Hessian. -/
theorem actualGraph_indexed_true_pressure_produces_common_native_first_holder_jet
    {J : Type*} (F : J→Ix3→ActualGraphFullJet→ℝ) (G : J→ActualGraphFullJet→ℝ)
    (u : J→SpaceModel→ℝ) (L : NNReal) (hu : ∀ a,LipschitzWith L (u a))
    (z : SpaceModel) (R d ell0 M : ℝ) (hR : 0<R) (hr : R≤1)
    (hD : 3*R<d) (he : 0<ell0) (M0 : 0≤M) (K : J→Set ActualGraphFullJet)
    (hf : ∀ a i b,b∈K a→DifferentiableAt ℝ (F a i) b)
    (hfD : ∀ a i,ContinuousOn (fderiv ℝ (F a i)) (K a))
    (hg : ∀ a b,b∈K a→DifferentiableAt ℝ (G a) b)
    (hgD : ∀ a,ContinuousOn (fderiv ℝ (G a)) (K a))
    (Fprice : ∀ a i b,b∈K a→‖fderiv ℝ (F a i) b‖≤M)
    (Gprice : ∀ a b,b∈K a→‖fderiv ℝ (G a) b‖≤M)
    (ell : ∀ a b,b∈K a→∀ v : SpaceModel,ell0*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F a i) b (0,0,endUnitAxis j)*v j)*v i)
    (seg : ∀ a k,∀ h : ℝ,0 < |h|→|h|<R→
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R) →
        ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord (u a) (endUnitAxis k) h x t∈K a)
    (hF : ∀ a i,IntegrableOn (fun x=>F a i (actualGraphFullJetDisplay (u a) x)) (closedBall z d) volume)
    (hG : ∀ a,IntegrableOn (fun x=>G a (actualGraphFullJetDisplay (u a) x)) (closedBall z d) volume)
    (weak : ∀ a φ,ContDiff ℝ ∞ φ → tsupport φ⊆ball z d →
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F a i (actualGraphFullJetDisplay (u a) x))
        (fun x=>G a (actualGraphFullJetDisplay (u a) x)) φ x)=0) :
    ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ∀ a i,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C
        (graphDir (endUnitAxis i) (u a)) := by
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
  have B0 : 0≤M+(L:ℝ)*M := add_nonneg M0 (mul_nonneg L.coe_nonneg M0)
  apply actualGraph_same_indexed_uniform_first_jet_without_hessian_budget
    u L hu z R ell0 (M+(L:ℝ)*M) R hR hr he B0 hR
  intro a
  have I := actualGraph_compact_weak_rough_input
    (fun x i=>F a i (actualGraphFullJetDisplay (u a) x)) (fun x=>G a (actualGraphFullJetDisplay (u a) x))
    z (3*R) d hD (hF a) (hG a) (weak a)
  exact actualGraph_same_source_produces_prescribed_uniform_linear_quotients
    (F a) (G a) (K a) M M0 ell0 (hf a) (hfD a) (hg a) (hgD a) (Fprice a)
    (Gprice a) (ell a) (u a) L (hu a) U W inc R hShift (seg a) I

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_indexed_true_pressure_produces_common_native_first_holder_jet