import C30RLead14AngleRaw
import TOD4_GRAPH_ACTUAL_OBSERVER_ORIGINAL_RESERVE_R5
import TOD4_GRAPH_ACTUAL_CHRISTOFFEL_JET_PRICES_R4
import Mathlib.Analysis.Calculus.ContDiff.WithLp

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "D" => @normActualOrdinaryPartial SpaceTimeModel _ _

def c30rLead14TrueObserverJetConstant (a b C L : ℝ) : ℝ :=
  let A := 16*b^2*a
  let B := b+A+4*b*(4*a*b+8*a*A)
  let J := 16*B*C
  let Q := 16*C*J
  let W := L^(-(1/2):ℝ)+(1/2)*L^(-(3/2):ℝ)*Q+(3/4)*L^(-(5/2):ℝ)*Q^2
  4*W*J

set_option maxHeartbeats 0 in
theorem c30rLead14_written_observer_vector_differentiates_twice_by_its_scalar_slots
    (V : SpaceTimeModel→SpaceTimeModel) (x u v : SpaceTimeModel)
    (C : ContDiffAt ℝ 2 V x) (i : Ix4) :
    fderiv ℝ (fderiv ℝ V) x u v i=
      D (D (fun y=>V y i) v) u x := by
  let R : (SpaceTimeModel→L[ℝ]SpaceTimeModel)→L[ℝ]ℝ :=
    (axisRead i).comp (ContinuousLinearMap.apply ℝ SpaceTimeModel v)
  have eq : (fun y=>D (fun z=>V z i) v y)=ᶠ[𝓝 x] (R∘fderiv ℝ V) := by
    filter_upwards [C.eventually (by decide)] with y Y
    exact (actualGraph_observer_field_coordinate_differentiates V y v
      (Y.differentiableAt (by decide)) i).symm
  change _=fderiv ℝ (fun y=>D (fun z=>V z i) v y) x u
  rw [eq.fderiv_eq]
  have d := ((C.fderiv_right (m:=1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  rw [(R.hasFDerivAt.comp x d).fderiv]
  rfl

/-- The real original smooth clock, not a supplied observer field,
gives its zeroth, first and second ordinary jets on the original four
coordinate axes. The only ambient price is the paper's 2/0/3 reserve. -/
theorem c30rLead14_actual_temporal_observer_from_original_axis_reserve
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (x : SpaceTimeModel) (X : x∈O)
    (hG : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (hInv : ∀ y∈O,IsUnit (G y).det) (hσ : ContDiffAt ℝ 3 σ x)
    (a b C L : ℝ) (ap : 0≤a) (bp : 0≤b) (Cp : 0≤C) (Lp : 0<L)
    (hL : L≤graphActualClockSquare G σ x)
    (hB : graphMatrixPrice (G x)⁻¹ b)
    (h₁ : ∀ r,graphMatrixPrice (graphMetricD G x (eAxis r)) a)
    (h₂ : ∀ r k,graphMatrixPrice (graphMetricDD G x (eAxis r) (eAxis k)) a)
    (σ₀ : ∀ i,|graphActualClockCovector σ x i|≤C)
    (σ₁ : ∀ i r,|D (fun y=>graphActualClockCovector σ y i) (eAxis r) x|≤C)
    (σ₂ : ∀ i r k,|D (D (fun y=>graphActualClockCovector σ y i) (eAxis r)) (eAxis k) x|≤C) :
    let V := graphActualTemporalObserver G σ
    let A := c30rLead14TrueObserverJetConstant a b C L
    ContDiffAt ℝ 2 V x ∧ actualGraphWrittenCoordinateBound A (V x) ∧
      (∀ r,actualGraphWrittenCoordinateBound A (fderiv ℝ V x (eAxis r))) ∧
      ∀ r k,actualGraphWrittenCoordinateBound A (fderiv ℝ (fderiv ℝ V) x (eAxis r) (eAxis k)) := by
  intro V A
  have Q (r k i : Ix4) :
      NormActualTwoJetBudget (fun y=>V y i) x (eAxis r) (eAxis k) A 1 1 :=
    actualGraph_observer_jets_from_original_reserve G σ O Oo hG hInv x (eAxis r) (eAxis k) X
      hσ a b C L ap bp Cp Lp hL hB (h₁ r) (h₁ k) (h₂ r k) σ₀ (fun i=>σ₁ i r) (fun i=>σ₁ i k)
      (fun i=>σ₂ i r k) i
  have VS : ContDiffAt ℝ 2 V x := (contDiffAt_piLp 2).2 (fun i=>(Q 0 0 i).reg)
  have VD := VS.differentiableAt (by decide)
  refine ⟨VS,(fun i=>(Q 0 0 i).val),?_,?_⟩
  · intro r i
    rw [actualGraph_observer_field_coordinate_differentiates V x (eAxis r) VD i]
    simpa only [mul_one] using (Q r r i).du
  · intro r k i
    rw [c30rLead14_written_observer_vector_differentiates_twice_by_its_scalar_slots V x (eAxis r) (eAxis k) VS i]
    simpa only [mul_one] using (Q k r i).second

theorem c30rLead14_original_metric_second_jet_pays_actual_Christoffel_prices
    (G : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O) (x : SpaceTimeModel) (X : x∈O)
    (hG : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O) (hInv : ∀ y∈O,IsUnit (G y).det)
    (a b : ℝ) (ap : 0≤a) (bp : 0≤b) (hB : graphMatrixPrice (G x)⁻¹ b)
    (h₁ : ∀ r,graphMatrixPrice (graphMetricD G x (eAxis r)) a)
    (h₂ : ∀ r k,graphMatrixPrice (graphMetricDD G x (eAxis r) (eAxis k)) a) :
    let A := 6*b*a
    let A₁ := 6*(16*b^2*a+b)*a
    (∀ d i l,|christoffel G x d i l|≤A)∧
      ∀ d i l k,|chartPartial (fun y=>christoffel G y d i l) x k|≤A₁ := by
  intro A A₁
  have G₂ (i l : Ix4) : ContDiffAt ℝ 2 (fun y=>G y i l) x :=
    ((hG i l).contDiffAt (Oo.mem_nhds X)).of_le (by simp)
  have e (i l k : Ix4) : DifferentiableAt ℝ (fun y=>(G y)⁻¹ i l) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn O G hG
      (fun y Y=>(hInv y Y).ne_zero) i l).contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
  have p (d i l k : Ix4) :
      |christoffel G x d i l|≤A∧|chartPartial (fun y=>christoffel G y d i l) x k|≤A₁ := by
    obtain ⟨r,_,_⟩ := actualGraph_observer_inverse_jet_price G O Oo hG hInv x (eAxis k) (eAxis k)
      X a b ap bp hB (h₁ k) (h₁ k) (h₂ k k)
    exact actualGraph_christoffel_actual_two_prices G x d i l k a b (16*b^2*a) ap bp
      (by positivity) G₂ (fun i l k=>h₁ k i l) (fun i l s=>h₂ s k i l)
      (fun i l=>e i l k) hB (fun i l=>r i l)
  exact ⟨(fun d i l=>(p d i l 0).1),(fun d i l k=>(p d i l k).2)⟩

theorem c30rLead14_original_clock_and_metric_jets_pay_the_actual_clock_hessian_axes
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (A C : ℝ) (A0 : 0≤A) (C0 : 0≤C)
    (g : ∀ d i l,|christoffel G x d i l|≤A)
    (σ₀ : ∀ i,|graphActualClockCovector σ x i|≤C)
    (σ₁ : ∀ i l,|fderiv ℝ (fderiv ℝ σ) x (eAxis i) (eAxis l)|≤C) :
    ∀ i l,|c30rLead14ActualClockHessian G σ x (eAxis i) (eAxis l)|≤C+4*A*C := by
  intro i l
  let W := chartGamma G x (eAxis i) (eAxis l)
  have E : fderiv ℝ σ x W=∑ d : Ix4,W d*graphActualClockCovector σ x d := by
    conv_lhs => rw [←sum_smul_eAxis W]
    simp only [map_sum,map_smul,smul_eq_mul,graphActualClockCovector,chartPartial]
  have P (d : Ix4) : |W d*graphActualClockCovector σ x d|≤A*C := by
    rw [abs_mul,show W d=christoffel G x d i l from actualGraph_christoffel_axes G x i l d]
    exact mul_le_mul (g d i l) (σ₀ d) (abs_nonneg _) A0
  have tb : |fderiv ℝ σ x W|≤4*A*C := by
    rw [E]
    calc
      _ ≤ ∑ d : Ix4,|W d*graphActualClockCovector σ x d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Ix4,A*C := Finset.sum_le_sum (fun d _=>P d)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  exact (abs_sub _ _).trans (add_le_add (σ₁ i l) tb)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_temporal_observer_from_original_axis_reserve
#print axioms EMClassification.Tod4.c30rLead14_original_metric_second_jet_pays_actual_Christoffel_prices
#print axioms EMClassification.Tod4.c30rLead14_original_clock_and_metric_jets_pay_the_actual_clock_hessian_axes
