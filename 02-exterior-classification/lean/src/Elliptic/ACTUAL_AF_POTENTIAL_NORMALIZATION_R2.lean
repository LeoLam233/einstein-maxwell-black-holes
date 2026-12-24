import TOD4_AF_ORIGINAL_PRIMITIVE_TRACE_R3
import TOD4_AF_POTENTIAL_LIMIT_R7
import TOD4_HORIZONTAL_PRODUCT_BRACKET_R2

/-! Both AF additive constants of the actual original potentials.
A single selected orientation, original end chart, common real rate,
and both derivative estimates feed the same uniform limit theorem. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
noncomputable section

theorem originalEndAxes_unit_pair :
    ∃ e v : SpaceModel, ‖e‖=1 ∧ ‖v‖=1 ∧ inner ℝ e v=0 := by
  let e := horizontalSpatialAxis 0
  let v := horizontalSpatialAxis 1
  have he : inner ℝ e e = 1 := by
    rw [PiLp.inner_apply]
    simp [e,horizontalSpatialAxis]
  have hv : inner ℝ v v = 1 := by
    rw [PiLp.inner_apply]
    simp [v,horizontalSpatialAxis]
  have hOrth : inner ℝ e v = 0 := by
    simp [e,v,horizontalSpatialAxis,PiLp.inner_apply]
  rw [real_inner_self_eq_norm_sq] at he hv
  refine ⟨e,v,?_,?_,hOrth⟩
  · nlinarith only [he,norm_nonneg e]
  · nlinarith only [hv,norm_nonneg v]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def originalPotentialPrice (C δ : ℝ) : ℝ :=
  C/δ+6*C/(2:ℝ)^(-1-δ : ℝ)

theorem actualOriginalTailPrimitive_normalize
    (H : ClassificationInput (M:=M) (S:=S)) (B : MetricField M) (a : M → ℝ)
    (ha : ∀ y ∈ H.outside, HasMFDerivAt STModel RModel a y (B y (H.T y)))
    (hAs : ∀ y ∈ H.outside, ∀ t : ℝ, a (H.flow.eval t y) = a y)
    (R δ C : ℝ) (hR : 0 < R) (hRH : H.R ≤ R) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCont : ContinuousOn (originalTailMaxwellContraction H B) {x : SpaceModel | R < ‖x‖})
    (hPrice : ∀ x : SpaceModel, R < ‖x‖ →
      ‖originalTailMaxwellContraction H B x‖ ≤ C*‖x‖^(-1-δ : ℝ)) :
    ∃ f : M → ℝ, (∀ y ∈ H.outside, HasMFDerivAt STModel RModel f y (B y (H.T y))) ∧
      (∀ y ∈ H.outside, ∀ t : ℝ, f (H.flow.eval t y) = f y) ∧
      ∀ x : SpaceModel, max (2*R) (R+1)<‖x‖ →
        ‖f (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice C δ*‖x‖^(-δ : ℝ) := by
  obtain ⟨e,v,he,hv,hev⟩ := originalEndAxes_unit_pair
  have hDer (x : SpaceModel) (hx : R < ‖x‖) :
      HasFDerivAt (a ∘ H.selectedEnd.ι) (originalTailMaxwellContraction H B x) x :=
    actualOriginalTailPrimitive_hasFDerivAt H B a ha x (hRH.trans_lt hx)
  obtain ⟨l,_,hl⟩ := originalFarPotential_uniform_limit
    (a ∘ H.selectedEnd.ι) (originalTailMaxwellContraction H B) R δ C hR hδ hC
    hCont hDer hPrice e v he hv hev
  obtain ⟨hf,hSf⟩ := originalPrimitive_shift_const H B a ha hAs l
  exact ⟨fun y => a y-l,hf,hSf,fun x hx => hl x hx⟩

theorem actualOriginalBothPotentials_normalizedOnEnd
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (R δ CF CG : ℝ) (hR : 0 < R) (hRH : H.R ≤ R) (hδ : 0 < δ)
    (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (hFCont : ContinuousOn (originalTailMaxwellContraction H H.F) {x : SpaceModel | R < ‖x‖})
    (hGCont : ContinuousOn (originalTailMaxwellContraction H (actualOrientedDual o H.g H.F))
      {x : SpaceModel | R < ‖x‖})
    (hFPrice : ∀ x : SpaceModel, R < ‖x‖ →
      ‖originalTailMaxwellContraction H H.F x‖ ≤ CF*‖x‖^(-1-δ : ℝ))
    (hGPrice : ∀ x : SpaceModel, R < ‖x‖ →
      ‖originalTailMaxwellContraction H (actualOrientedDual o H.g H.F) x‖ ≤ CG*‖x‖^(-1-δ : ℝ)) :
    let G := actualOrientedDual o H.g H.F
    ∃ a b : M → ℝ,
      (∀ y ∈ H.outside, HasMFDerivAt STModel RModel a y (H.F y (H.T y))) ∧
      (∀ y ∈ H.outside, HasMFDerivAt STModel RModel b y (G y (H.T y))) ∧
      (∀ y ∈ H.outside, ∀ t : ℝ, a (H.flow.eval t y) = a y ∧ b (H.flow.eval t y) = b y) ∧
      ∀ x : SpaceModel, max (2*R) (R+1)<‖x‖ →
        ‖a (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice CF δ*‖x‖^(-δ : ℝ) ∧
          ‖b (H.selectedEnd.ι x)‖ ≤ originalPotentialPrice CG δ*‖x‖^(-δ : ℝ) := by
  let G := actualOrientedDual o H.g H.F
  obtain ⟨a,ha,haS⟩ := actualGlobalElectricPrimitive_stationary H
  obtain ⟨b,hb,hbS⟩ := actualGlobalMagneticPrimitive_stationary H o
  obtain ⟨a',ha',has',haR⟩ := actualOriginalTailPrimitive_normalize H H.F a ha haS
    R δ CF hR hRH hδ hCF hFCont hFPrice
  obtain ⟨b',hb',hbs',hbR⟩ := actualOriginalTailPrimitive_normalize H G b hb hbS
    R δ CG hR hRH hδ hCG hGCont hGPrice
  exact ⟨a',b',ha',hb',fun y hy t => ⟨has' y hy t,hbs' y hy t⟩,fun x hx => ⟨haR x hx,hbR x hx⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalEndAxes_unit_pair
#print axioms EMClassification.Tod4.actualOriginalTailPrimitive_normalize
#print axioms EMClassification.Tod4.actualOriginalBothPotentials_normalizedOnEnd