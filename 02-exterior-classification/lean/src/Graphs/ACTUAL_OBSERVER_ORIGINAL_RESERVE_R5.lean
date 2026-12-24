import TOD4_GRAPH_ACTUAL_OBSERVER_PHYSICAL_JETS_R6

/-! The original angle lemma's derivative reserve, 2/0/3.
The true observer's coordinate jets depend only on the stated
metric, inverse metric, and clock prices. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Matrix Topology BigOperators ContDiff
noncomputable section

local notation "D" => @normActualOrdinaryPartial SpaceTimeModel _ _

theorem actualGraph_observer_jets_from_original_reserve
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (O : Set SpaceTimeModel) (hO : IsOpen O)
    (hG : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) O)
    (hInv : ∀x∈O,IsUnit (G x).det) (x u v : SpaceTimeModel) (hx : x∈O)
    (hσ : ContDiffAt ℝ 3 σ x) (a b C L : ℝ) (ha : 0≤a) (hb : 0≤b) (hC : 0≤C) (hL : 0<L)
    (hClock : L≤graphActualClockSquare G σ x)
    (hB : graphMatrixPrice (G x)⁻¹ b)
    (hU : graphMatrixPrice (graphMetricD G x u) a)
    (hV : graphMatrixPrice (graphMetricD G x v) a)
    (hUV : graphMatrixPrice (graphMetricDD G x u v) a)
    (hσ0 : ∀ i,|graphActualClockCovector σ x i|≤C)
    (hσU : ∀ i,|D (fun y=>graphActualClockCovector σ y i) u x|≤C)
    (hσV : ∀ i,|D (fun y=>graphActualClockCovector σ y i) v x|≤C)
    (hσUV : ∀ i,|D (D (fun y=>graphActualClockCovector σ y i) u) v x|≤C) :
    let A := 16*b^2*a
    let B := b+A+4*b*(4*a*b+8*a*A)
    let J := 16*B*C
    let Q := 16*C*J
    let W := L^(-(1/2):ℝ)+(1/2)*L^(-(3/2):ℝ)*Q+(3/4)*L^(-(5/2):ℝ)*Q^2
    ∀ i,NormActualTwoJetBudget (fun y=>graphActualTemporalObserver G σ y i) x u v (4*W*J) 1 1 := by
  let A := 16*b^2*a
  let S := 4*b*(4*a*b+8*a*A)
  let B := b+A+S
  have a0 : 0≤A := by positivity
  have s0 : 0≤S := by positivity
  have b0 : 0≤B := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := actualGraph_observer_inverse_jet_price G O hO hG hInv x u v hx a b ha hb hB hU hV hUV
  have Inv (i j : Ix4) : NormActualTwoJetBudget (fun y=>(G y)⁻¹ i j) x u v B 1 1 := by
    refine ⟨?_,(hB i j).trans (by change b≤b+A+S;linarith only [a0,s0]),?_,?_,?_⟩
    · exact (((actualMatrix_inverse_coefficient_contDiffOn O G hG
        (fun y hy=>(hInv y hy).ne_zero) i j).contDiffAt (hO.mem_nhds hx)).of_le (by simp))
    · simpa only [mul_one,graphMetricD] using (h₁ i j).trans (show A≤B by change A≤b+A+S;linarith only [hb,s0])
    · simpa only [mul_one,graphMetricD] using (h₂ i j).trans (show A≤B by change A≤b+A+S;linarith only [hb,s0])
    · simpa only [mul_one,graphMetricDD] using (h₃ i j).trans (show S≤B by change S≤b+A+S;linarith only [hb,a0])
  have hj (i : Ix4) : NormActualTwoJetBudget (fun y=>graphActualClockCovector σ y i) x u v C 1 1 :=
    ⟨actualGraph_clock_covector_smooth_two σ x hσ i,hσ0 i,
      by simpa only [mul_one] using hσU i,by simpa only [mul_one] using hσV i,
      by simpa only [mul_one] using hσUV i⟩
  exact actualGraph_observer_jets_from_inverse_clock G σ x u v B C L b0 hC hL hClock Inv hj

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_observer_jets_from_original_reserve
