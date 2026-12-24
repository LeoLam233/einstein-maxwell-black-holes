import TOD2_NORM_ORIGINAL_INVERSE_SECOND_RATE_R6
import TOD2_NORM_FINITE_TWO_JET_SUM_R3
import TOD2_NORM_ORIGINAL_KID_COMPONENTS_C2
import TOD2_NORM_ORIGINAL_KILLING_FULL_O2_R2
import TOD2_NORM_ORIGINAL_ACTUAL_LAPSE_SHIFT_READ_R4

/-! C30R's f, defined using the very original g,T. Both ordinary
derivatives follow from the exact lapse/shift identity in a
whole far germ, not from differentiating a pointwise estimate. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4410
set_option maxHeartbeats 3150000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_actual_lapse_square_derivative_weights
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
      let f := H.normOriginalActualLapseSquare
      ContDiffAt ℝ 2 f x ∧ 0<f x ∧
      (∀i:Ix3,|D f (endUnitAxis i) x|≤C*‖x‖^(-1-H.selectedEnd.exponent:ℝ)) ∧
      ∀i j:Ix3,|D (D f (endUnitAxis i)) (endUnitAxis j) x|≤
        C*‖x‖^(-2-H.selectedEnd.exponent:ℝ) := by
  obtain ⟨R₁,h₁,A,a0,p,_,_,T⟩ := H.norm_original_Killing_full_same_limit_O2
  obtain ⟨R₂,_,smooth⟩ := H.norm_original_Killing_rows_are_C2
  obtain ⟨R₃,_,supply⟩ := H.norm_original_far_selected_chart_supply
  obtain ⟨R₄,_,base⟩ := H.norm_original_tail_same_far_coercive
  obtain ⟨R₅,_,identity⟩ := H.norm_original_actual_KID_lapse_shift_relation
  obtain ⟨B,b0,AF⟩ := norm_original_AF_actual_ordinary_words H.selectedEnd.af
  let rTail := max (max R₁ R₂) (max (max R₃ R₄) R₅)
  let K := 2+36*B+(1296*B^2+36*B)
  have k0 : 0≤K := by positivity
  let C := 4*A*A+9*(4*(4*K*A)*A)
  have c0 : 0<C := by dsimp [C];positivity
  refine ⟨rTail,h₁.trans ((le_max_left R₁ R₂).trans (le_max_left _ _)),C,c0,?_⟩
  intro x hx f
  have interests : (R₁<‖x‖ ∧ R₂<‖x‖) ∧ (R₃<‖x‖ ∧ R₄<‖x‖) ∧ R₅<‖x‖ := by
    simpa only [rTail,max_lt_iff] using hx
  obtain ⟨⟨x₁,x₂⟩,⟨x₃,x₄⟩,x₅⟩ := interests
  let z := fun i:Ix4=>fun y:E=>H.normOriginalGlobalKillingRows y i
  let k := fun y:E=>(H.endMetric y)⁻¹
  let poly := fun y:E=>z 0 y*z 0 y-∑a:Ix3,∑b:Ix3,k y a b*z a.succ y*z b.succ y
  let p₀ := H.selectedEnd.ι x
  let O := normEndTailGerm H p₀ R₃
  let α := H.selectedEnd.exponent
  let w := ‖x‖^(-1-α:ℝ)
  let v := ‖x‖^(-2-α:ℝ)
  have one : 1≤‖x‖ := ((le_max_right H.R 1).trans h₁).trans x₁.le
  have wJ := norm_original_AF_power_products ‖x‖ α one H.selectedEnd.af.1
  obtain ⟨openO,xO,farO,domO,invO,_⟩ := supply x x₃
  have hg (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>H.endMetric y a b) O :=
    fun y hy=>(H.norm_actual_original_endMetric_contDiffAt_top p₀ (farO y hy) (domO y hy)
      a b).contDiffWithinAt
  have rates := AF x (H.beyond_original_radius.le.trans_lt (farO x xO))
    (zero_lt_one.trans_le one) (fun i j=>((hg i j).contDiffAt (openO.mem_nhds xO)).of_le (by simp))
  have kVal := (base x x₄).2.2
  have L₀ : 2≤K := by dsimp [K];nlinarith only [b0,mul_nonneg (by norm_num : (0:ℝ)≤1296) (sq_nonneg B)]
  have L₁ : 36*B≤K := by dsimp [K];nlinarith only [b0,mul_nonneg (by norm_num : (0:ℝ)≤1296) (sq_nonneg B)]
  have L₂ : 1296*B^2+36*B≤K := by dsimp [K];ring_nf;linarith
  have hJet (i j a b : Ix3) : NormActualTwoJetBudget (fun y=>k y a b)
      x (endUnitAxis i) (endUnitAxis j) K w v := by
    have r : ContDiffAt ℝ 2 (fun y=>k y a b) x :=
      ((actualMatrix_inverse_coefficient_contDiffOn O H.endMetric hg
        (fun y hy=>(invO y hy).ne_zero) a b).contDiffAt (openO.mem_nhds xO)).of_le (by simp)
    have First (c : Ix3) : |D (fun y=>k y a b) (endUnitAxis c) x|≤K*w := by
      have e := norm_original_far_derivative_inverse_price H.endMetric O openO hg invO x (endUnitAxis c)
        xO a b (B*w) kVal (fun l m=>rates.1 l m c)
      exact (e.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right L₁ wJ.1)
    have Second := norm_original_spatial_inverse_second_directional_price
      H.endMetric O openO hg invO x (endUnitAxis i) (endUnitAxis j) xO a b B w v
      b0.le wJ.1 wJ.2.1 wJ.2.2 kVal
      (fun l m=>rates.1 l m i) (fun l m=>rates.1 l m j)
      (fun l m=>rates.2.1 l m i j)
    exact ⟨r,(kVal a b).trans L₀,First i,First j,Second.trans (mul_le_mul_of_nonneg_right L₂ wJ.2.1)⟩
  have tJet (i j : Ix3) (a : Ix4) : NormActualTwoJetBudget (z a)
      x (endUnitAxis i) (endUnitAxis j) A w v :=
    ⟨smooth x x₂ a,((T x x₁).1 a).1,(T x x₁).2.1 a i,
      (T x x₁).2.1 a j,(T x x₁).2.2 a i j⟩
  have geom : ∀y:E,R₅<‖y‖→f y=poly y := by
    intro y hy
    have eq := (identity y hy).2.2
    change (-z 0 y)^2=f y+∑a:Ix3,∑b:Ix3,k y a b*z a.succ y*z b.succ y at eq
    unfold poly
    nlinarith only [eq]
  have U : IsOpen {y:E|R₅<‖y‖} := isOpen_lt continuous_const continuous_norm
  have ev (y : E) (hy : R₅<‖y‖) : f=ᶠ[𝓝 y] poly :=
    (U.eventually_mem hy).mono (fun y' hy'=>geom y' hy')
  have jed (d : E) : D f d=ᶠ[𝓝 x] D poly d :=
    (U.eventually_mem x₅).mono (fun y hy=>congrArg (fun L:E→L[ℝ]ℝ=>L d) (ev y hy).fderiv_eq)
  have orth (i j : Ix3) : NormActualTwoJetBudget poly x (endUnitAxis i) (endUnitAxis j) C w v :=
    norm_actual_pair_polynomial_two_jets k z x (endUnitAxis i) (endUnitAxis j)
      K A w v k0 a0.le wJ.1 wJ.2.1 wJ.2.2 (hJet i j) (tJet i j)
  refine ⟨(orth 0 0).reg.congr_of_eventuallyEq (ev x x₅),(identity x x₅).1,?_,?_⟩
  · intro i
    rw [(jed (endUnitAxis i)).self_of_nhds]
    exact (orth i i).du
  · intro i j
    have sec : D (D f (endUnitAxis i)) (endUnitAxis j) x=
        D (D poly (endUnitAxis i)) (endUnitAxis j) x :=
      congrArg (fun L:E→L[ℝ]ℝ=>L (endUnitAxis j)) (jed (endUnitAxis i)).fderiv_eq
    rw [sec]
    exact (orth i j).second

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_actual_lapse_square_derivative_weights

