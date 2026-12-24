import integration_tod3.RestActualNativeQuadraticSourcesAllOrders
import integration_tod3.RestActualRemainderHessianLogStep
import integration_tod3.RestActualOrdinaryRemainderInterior

open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

/-- A genuine ambient Cartesian weighted jet on the same original
exterior. Choosing weight 1 or 1+log r recovers the manuscript's
ordinary and logarithmic rates respectively. -/
def actualOuterDirectionalWeightedRate
    (f : SpaceModel→ℝ) (k : ℕ) (w₀ : SpaceModel→ℝ) : Prop :=
  ∃ R≥1,∃ A≥0,∀ x : SpaceModel,R<‖x‖→|f x|≤A*w₀ x/‖x‖^k

def actualOuterAllCartesianWeightedRates
    (f : SpaceModel→ℝ) (k : ℕ) (w₀ : SpaceModel→ℝ) : Prop :=
  ∀ I : List Ix3,actualOuterDirectionalWeightedRate (restTrueCartesianIterated I f) (I.length+k) w₀

theorem actualOuter_same_cartesian_weighted_price_add
    (f g : SpaceModel→ℝ) (k : ℕ) (w₀ : SpaceModel→ℝ)
    (F : actualOuterDirectionalWeightedRate f k w₀) (G : actualOuterDirectionalWeightedRate g k w₀) :
    actualOuterDirectionalWeightedRate (fun x=>f x+g x) k w₀ := by
  obtain ⟨R,R1,A,A0,P⟩ := F
  obtain ⟨S,_S1,B,B0,Q⟩ := G
  refine ⟨max R S,R1.trans (le_max_left _ _),A+B,add_nonneg A0 B0,fun x X=>?_⟩
  exact ((abs_add_le _ _).trans (add_le_add (P x ((le_max_left _ _).trans_lt X))
      (Q x ((le_max_right _ _).trans_lt X)))).trans_eq (by ring)

theorem actualOuter_same_cartesian_weighted_price_mul
    (f g : SpaceModel→ℝ) (j k : ℕ) (w₀ w₁ : SpaceModel→ℝ)
    (F : actualOuterDirectionalWeightedRate f j w₀) (G : actualOuterDirectionalWeightedRate g k w₁) :
    actualOuterDirectionalWeightedRate (fun x=>f x*g x) (j+k) (fun x=>w₀ x*w₁ x) := by
  obtain ⟨R,R1,A,A0,P⟩ := F
  obtain ⟨S,_S1,B,B0,Q⟩ := G
  refine ⟨max R S,R1.trans (le_max_left _ _),A*B,mul_nonneg A0 B0,fun x X=>?_⟩
  have a := P x ((le_max_left _ _).trans_lt X)
  have b := Q x ((le_max_right _ _).trans_lt X)
  rw [abs_mul]
  exact (mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq (by rw [pow_add]; ring)

theorem actualOuter_same_cartesian_weighted_price_eventually_congr
    (f g : SpaceModel→ℝ) (k : ℕ) (w₀ : SpaceModel→ℝ) (R : ℝ)
    (E : EqOn f g (restActualExteriorOpen R))
    (H : actualOuterDirectionalWeightedRate f k w₀) :
    actualOuterDirectionalWeightedRate g k w₀ := by
  obtain ⟨S,S1,A,A0,P⟩ := H
  refine ⟨max S R,S1.trans (le_max_left _ _),A,A0,fun x X=>?_⟩
  rw [←E (show x∈restActualExteriorOpen R from (le_max_right _ _).trans_lt X)]
  exact P x ((le_max_left _ _).trans_lt X)

theorem actualOuter_same_all_cartesian_rate_derivative
    (f : SpaceModel→ℝ) (k : ℕ) (w₀ : SpaceModel→ℝ)
    (h : actualOuterAllCartesianWeightedRates f k w₀) (i : Ix3) :
    actualOuterAllCartesianWeightedRates (graphDir (endUnitAxis i) f) (k+1) w₀ := by
  intro I
  rw [←restTrueCartesianIterated_append_one]
  convert h (I++[i]) using 1
  simp only [List.length_append,List.length_singleton]
  omega

/-- Real Leibniz on the same original Euclidean end preserves all
actual weighted word rates, and adds their physical radial powers.
In particular a genuinely pure factor times a logarithmic one
never has to lose or square the logarithm. -/
theorem actualOuter_same_all_cartesian_weighted_rates_multiply
    (R : ℝ) (f g : SpaceModel→ℝ) (j k : ℕ) (w₀ w₁ : SpaceModel→ℝ)
    (F : ContDiffOn ℝ ∞ f (restActualExteriorOpen R))
    (G : ContDiffOn ℝ ∞ g (restActualExteriorOpen R))
    (P : actualOuterAllCartesianWeightedRates f j w₀)
    (Q : actualOuterAllCartesianWeightedRates g k w₁) :
    actualOuterAllCartesianWeightedRates (fun x=>f x*g x) (j+k) (fun x=>w₀ x*w₁ x) := by
  let U := restActualExteriorOpen R
  have Uo : IsOpen U := rest_actual_exterior_isOpen R
  intro I
  induction I generalizing f g j k with
  | nil =>
    have P₀ : actualOuterDirectionalWeightedRate f j w₀ := by
      simpa only [restTrueCartesianIterated,List.length_nil,zero_add] using P []
    have Q₀ : actualOuterDirectionalWeightedRate g k w₁ := by
      simpa only [restTrueCartesianIterated,List.length_nil,zero_add] using Q []
    simpa only [restTrueCartesianIterated,List.length_nil,zero_add] using
      actualOuter_same_cartesian_weighted_price_mul f g j k w₀ w₁ P₀ Q₀
  | cons i I ih =>
    let a := graphDir (endUnitAxis i) f
    let b := graphDir (endUnitAxis i) g
    have FA : ContDiffOn ℝ ∞ a U := rest_actual_ordinary_direction_smooth_on_open U Uo f F i
    have GB : ContDiffOn ℝ ∞ b U := rest_actual_ordinary_direction_smooth_on_open U Uo g G i
    have A := ih a g (j+1) k FA G (actualOuter_same_all_cartesian_rate_derivative f j w₀ P i) Q
    have B := ih f b j (k+1) F GB P (actualOuter_same_all_cartesian_rate_derivative g k w₁ Q i)
    let s := fun x=>a x*g x
    let t := fun x=>f x*b x
    have E : EqOn (graphDir (endUnitAxis i) (fun x=>f x*g x)) (fun x=>s x+t x) U := by
      intro x X
      have Fx := (F.contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
      have Gx := (G.contDiffAt (Uo.mem_nhds X)).differentiableAt (by simp)
      change fderiv ℝ (fun x=>f x*g x) x (endUnitAxis i)=_
      have J := (Fx.hasFDerivAt.mul Gx.hasFDerivAt).fderiv
      change fderiv ℝ (fun x=>f x*g x) x=_ at J
      rw [J,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
      change f x*b x+g x*a x=a x*g x+f x*b x
      ring
    have J : EqOn (fun x=>restTrueCartesianIterated I s x+restTrueCartesianIterated I t x)
        (restTrueCartesianIterated (i::I) (fun x=>f x*g x)) U := by
      intro x X
      have M : ([i]++I).Perm (I++[i]) := List.perm_append_comm
      have MP := rest_actual_Cartesian_word_perm_physically_smooth U Uo (fun x=>f x*g x) (F.mul G) M X
      change restTrueCartesianIterated (i::I) (fun x=>f x*g x) x=_ at MP
      rw [MP,restTrueCartesianIterated_append_one]
      exact ((rest_actual_repeated_Cartesian_congr_open U Uo _ _ E I X).trans
         (rest_actual_repeated_Cartesian_add_open U Uo s t (FA.mul G) (F.mul GB) I X)).symm
    have aP : actualOuterDirectionalWeightedRate (restTrueCartesianIterated I s) ((i::I).length+(j+k)) (fun x=>w₀ x*w₁ x) := by
      convert A using 1
      simp only [List.length_cons]
      omega
    have bP : actualOuterDirectionalWeightedRate (restTrueCartesianIterated I t) ((i::I).length+(j+k)) (fun x=>w₀ x*w₁ x) := by
      convert B using 1
      simp only [List.length_cons]
      omega
    exact actualOuter_same_cartesian_weighted_price_eventually_congr _ _ _ _ R J
      (actualOuter_same_cartesian_weighted_price_add _ _ _ _ aP bP)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_cartesian_weighted_price_add
#print axioms EMClassification.Tod4.actualOuter_same_cartesian_weighted_price_mul
#print axioms EMClassification.Tod4.actualOuter_same_all_cartesian_rate_derivative
#print axioms EMClassification.Tod4.actualOuter_same_all_cartesian_weighted_rates_multiply
