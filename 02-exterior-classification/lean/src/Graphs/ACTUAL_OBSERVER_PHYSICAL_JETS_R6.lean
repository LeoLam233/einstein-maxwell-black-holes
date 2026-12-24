import TOD4_GRAPH_ACTUAL_OBSERVER_INVERSE_PRICES_R5
import TOD4_GRAPH_ACTUAL_OBSERVER_POWER_JETS_R3
import TOD4_GRAPH_ACTUAL_ANGLE_FIRST_GAIN

/-! Genuine written temporal observer and its two ordinary jets.
The common clock is α² := −g⁻¹(dσ,dσ), its lower bound is the one
from the physical temporal hypothesis, and stdout is the same V
used for the maximal graph angle. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Matrix Topology BigOperators ContDiff
noncomputable section

def graphActualClockCovector (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : Ix4→ℝ :=
  fun i=>chartPartial σ x i

def graphActualClockGradient (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : SpaceTimeModel :=
  WithLp.toLp 2 ((G x)⁻¹ *ᵥ graphActualClockCovector σ x)

def graphActualClockSquare (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  -(∑ i : Ix4,graphActualClockCovector σ x i * graphActualClockGradient G σ x i)

def graphActualTemporalObserver (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : SpaceTimeModel :=
  (-(graphActualClockSquare G σ x)^(-(1/2):ℝ)) • graphActualClockGradient G σ x

theorem actualGraph_clockGradient_written (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hG : IsUnit (G x).det) (u : SpaceTimeModel) :
    chartB G x u (graphActualClockGradient G σ x) = fderiv ℝ σ x u := by
  let P := graphActualClockCovector σ x
  let X := graphActualClockGradient G σ x
  have hA : G x *ᵥ X.ofLp=P := by
    change G x *ᵥ ((G x)⁻¹ *ᵥ P)=P
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hU : (∑ i : Ix4,u i*P i)=fderiv ℝ σ x u := by
    conv_rhs => rw [←sum_smul_eAxis u,map_sum]
    simp only [map_smul,smul_eq_mul,graphActualClockCovector,chartPartial,P]
  change chartB G x u X=_
  rw [chartB_eval,←hU,←hA]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualGraph_clockSquare_same_metric (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hG : IsUnit (G x).det) :
    chartB G x (graphActualClockGradient G σ x) (graphActualClockGradient G σ x)=
      -graphActualClockSquare G σ x := by
  have H := actualGraph_clockGradient_written G σ x hG (graphActualClockGradient G σ x)
  rw [H]
  unfold graphActualClockSquare
  rw [neg_neg]
  conv_lhs => rw [←sum_smul_eAxis (graphActualClockGradient G σ x),map_sum]
  simp only [map_smul,smul_eq_mul,graphActualClockCovector,chartPartial]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem actualGraph_temporalObserver_unit (G : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hG : IsUnit (G x).det) (q : 0<graphActualClockSquare G σ x) :
    chartB G x (graphActualTemporalObserver G σ x) (graphActualTemporalObserver G σ x)= -1 := by
  let Q := graphActualClockSquare G σ x
  have hInv : (Q^(-(1/2):ℝ))*(Q^(-(1/2):ℝ))=Q⁻¹ := by
    rw [←Real.rpow_add q,show (-(1/2):ℝ)+(-(1/2):ℝ)= -1 by norm_num,Real.rpow_neg_one]
  unfold graphActualTemporalObserver
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,actualGraph_clockSquare_same_metric G σ x hG]
  change (-Q^(-(1/2):ℝ))*(-Q^(-(1/2):ℝ)*(-Q))= -1
  rw [←mul_assoc,neg_mul_neg,hInv,mul_neg,inv_mul_cancel₀ q.ne']

local notation "D" => @normActualOrdinaryPartial SpaceTimeModel _ _

theorem actualGraph_clock_covector_smooth_two (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hσ : ContDiffAt ℝ 3 σ x) (i : Ix4) :
    ContDiffAt ℝ 2 (fun y=>graphActualClockCovector σ y i) x := by
  let L : (SpaceTimeModel→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (eAxis i)
  exact L.contDiff.contDiffAt.comp x (hσ.fderiv_right (m:=2) (by decide))

theorem actualGraph_observer_jets_from_inverse_clock
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (x u v : SpaceTimeModel)
    (B S L : ℝ) (hB : 0≤B) (hS : 0≤S) (hL : 0<L)
    (hLower : L≤graphActualClockSquare G σ x)
    (gInv : ∀ i j,NormActualTwoJetBudget (fun y=>(G y)⁻¹ i j) x u v B 1 1)
    (σJet : ∀ i,NormActualTwoJetBudget (fun y=>graphActualClockCovector σ y i) x u v S 1 1) :
    let J := 16*B*S
    let Q := 16*S*J
    let W := L^(-(1/2):ℝ)+(1/2)*L^(-(3/2):ℝ)*Q+(3/4)*L^(-(5/2):ℝ)*Q^2
    ∀ i,NormActualTwoJetBudget (fun y=>graphActualTemporalObserver G σ y i) x u v (4*W*J) 1 1 := by
  let J := 16*B*S
  let Q := 16*S*J
  let W := L^(-(1/2):ℝ)+(1/2)*L^(-(3/2):ℝ)*Q+(3/4)*L^(-(5/2):ℝ)*Q^2
  have j0 : 0≤J := by positivity
  have q0 : 0≤Q := by positivity
  have w0 : 0≤W := by positivity
  have grad (i : Ix4) : NormActualTwoJetBudget (fun y=>graphActualClockGradient G σ y i) x u v J 1 1 := by
    let H (k : Ix4) := fun y=>(G y)⁻¹ i k*graphActualClockCovector σ y k
    have h (k : Ix4) : NormActualTwoJetBudget (H k) x u v (4*B*S) 1 1 :=
      (gInv i k).mul hB hS zero_le_one zero_le_one (by norm_num) (σJet k)
    have vJ := norm_actual_two_jet_finite_sum Finset.univ H (fun _=>4*B*S) x u v 1 1 (fun k _=>h k)
    change NormActualTwoJetBudget (fun y=>∑ k : Ix4,H k y) x u v J 1 1
    have hJ : (∑ _k : Ix4,4*B*S)=J := by simp only [J,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    exact hJ ▸ vJ
  have sq : NormActualTwoJetBudget (graphActualClockSquare G σ) x u v Q 1 1 := by
    let H (i : Ix4) := fun y=>graphActualClockCovector σ y i*graphActualClockGradient G σ y i
    have h (i : Ix4) : NormActualTwoJetBudget (H i) x u v (4*S*J) 1 1 :=
      (σJet i).mul hS j0 zero_le_one zero_le_one (by norm_num) (grad i)
    have vQ := (norm_actual_two_jet_finite_sum Finset.univ H (fun _=>4*S*J) x u v 1 1 (fun k _=>h k)).neg
    have hQ : (∑ _i : Ix4,4*S*J)=Q := by simp only [Q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    exact hQ ▸ vQ
  have inv := actualGraph_nonpositive_power_two_jet _ x u v (-(1/2):ℝ) L Q (by norm_num) hL hLower q0 sq
  dsimp only at inv
  norm_num at inv
  have inv' : NormActualTwoJetBudget (fun y=>-(graphActualClockSquare G σ y)^(-(1/2):ℝ)) x u v W 1 1 := by
    exact inv.neg
  change ∀ i : Ix4,NormActualTwoJetBudget (fun y=>graphActualTemporalObserver G σ y i) x u v (4*W*J) 1 1
  intro i
  exact inv'.mul w0 j0 zero_le_one zero_le_one (by norm_num) (grad i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_clockGradient_written
#print axioms EMClassification.Tod4.actualGraph_clockSquare_same_metric
#print axioms EMClassification.Tod4.actualGraph_temporalObserver_unit
#print axioms EMClassification.Tod4.actualGraph_clock_covector_smooth_two
#print axioms EMClassification.Tod4.actualGraph_observer_jets_from_inverse_clock
