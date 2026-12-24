import integration_tod3.SpinActualGrowingWeightedAnnuli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual cylinder regularization weight has finite integral
together with its differentiated square-over-weight term. The
same height and same derivative norm are used; the infinite total
volume of the true cylindrical manifold is not bounded. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

def actualPhysicalSpinWeight (s : ℝ) : ℝ := ((1+s)^2)⁻¹

theorem actual_physical_spinWeight_positive (s : ℝ) (s0 : 0≤s) :
    0<actualPhysicalSpinWeight s := inv_pos.mpr (sq_pos_of_pos (by linarith only [s0]))

theorem actual_physical_spinWeight_derivative (s : ℝ) (s0 : 0≤s) :
    HasDerivAt actualPhysicalSpinWeight (-2/(1+s)^3) s := by
  have H0 : HasDerivAt (fun y : ℝ=>1+y) 1 s := (hasDerivAt_id s).const_add 1
  have H : HasDerivAt (fun y : ℝ=>(1+y)^2) (2*(1+s)) s := by
    convert H0.pow 2 using 1
    norm_num
  have nz : 1+s≠0 := (by linarith only [s0] : 0<1+s).ne'
  convert H.inv (pow_ne_zero 2 nz) using 1
  · rfl
  · field_simp [nz]

def actualPhysicalSpinWeightDerivativePrice (s a : ℝ) : ℝ :=
  (2*a)/(1+s)^3

def actualPhysicalSpinRegularizationDensity (s a : ℝ) : ℝ :=
  actualPhysicalSpinWeight s+(actualPhysicalSpinWeightDerivativePrice s a)^2/
    actualPhysicalSpinWeight s

theorem actual_physical_spin_regularizing_weight_pointwise
    (s a D r : ℝ) (s0 : 0≤s) (a0 : 0≤a) (aD : a≤D) (r0 : 0≤r) (rs : r≤s) :
    0≤actualPhysicalSpinRegularizationDensity s a ∧
    actualPhysicalSpinRegularizationDensity s a≤(1+4*D^2)/((1+r)^2) := by
  have p : 0<1+s := by linarith only [s0]
  have q : 0<1+r := by linarith only [r0]
  have ann : 0≤D := a0.trans aD
  have price : actualPhysicalSpinRegularizationDensity s a=
      1/(1+s)^2+4*a^2/(1+s)^4 := by
    unfold actualPhysicalSpinRegularizationDensity actualPhysicalSpinWeight actualPhysicalSpinWeightDerivativePrice
    field_simp [p.ne']
    ring
  have f2 : 0<(1+s)^2 := sq_pos_of_pos p
  have t2 : 1≤(1+s)^2 := by nlinarith only [s0,sq_nonneg s]
  have dom : (1+s)^2≤(1+s)^4 := calc
    _≤(1+s)^2*(1+s)^2 := le_mul_of_one_le_right f2.le t2
    _=_ := by ring
  have A : 4*a^2/(1+s)^4≤4*D^2/(1+s)^2 := by
    calc
      _≤4*D^2/(1+s)^4 := (div_le_div_iff_of_pos_right (by positivity)).mpr
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 aD _) (by norm_num))
      _≤_ := div_le_div_of_nonneg_left (by positivity) f2 dom
  have B : (1+r)^2≤(1+s)^2 := pow_le_pow_left₀ q.le (by linarith only [rs]) _
  constructor
  · unfold actualPhysicalSpinRegularizationDensity
    exact add_nonneg (actual_physical_spinWeight_positive s s0).le
      (div_nonneg (sq_nonneg _) (actual_physical_spinWeight_positive s s0).le)
  · rw [price]
    refine (add_le_add le_rfl A).trans ?_
    rw [←add_div]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos q) B

theorem actual_spin_regularization_weight_sum :
    Summable (fun n : ℕ=>((1+(n:ℝ))^2)⁻¹) := by
  have Q := Real.summable_nat_pow_inv.mpr (show 1<(2:ℕ) by decide)
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using (summable_nat_add_iff 1).mpr Q

set_option maxHeartbeats 750000 in
theorem actual_spin_regularization_weight_integrable_on_original_end_measure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (s a : X→ℝ)
    (sm : Measurable s) (am : AEStronglyMeasurable a μ)
    (D Vol : ℝ)
    (s0 : ∀ x,0≤s x) (a0 : ∀ x,0≤a x) (aD : ∀ x,a x≤D)
    (vol : ∀ n : ℕ,μ (s ⁻¹' Ico (n:ℝ) ((n:ℝ)+1))≤ENNReal.ofReal Vol) :
    Integrable (fun x=>actualPhysicalSpinRegularizationDensity (s x) (a x)) μ := by
  let C := 1+4*D^2
  let F := fun x=>actualPhysicalSpinRegularizationDensity (s x) (a x)
  let K (n : ℕ) := s ⁻¹' Ico (n:ℝ) ((n:ℝ)+1)
  let W (n : ℕ) := C*((1+(n:ℝ))^2)⁻¹
  have C0 : 0≤C := by unfold C; positivity
  have Kmeas (n : ℕ) : MeasurableSet (K n) := sm measurableSet_Ico
  have cover : (⋃ n,K n)=univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊s x⌋₊,Nat.floor_le (s0 x),Nat.lt_floor_add_one (s x)⟩
  have fm : AEStronglyMeasurable F μ := by
    unfold F actualPhysicalSpinRegularizationDensity actualPhysicalSpinWeight actualPhysicalSpinWeightDerivativePrice
    let b : X→ℝ := fun x=>1+s x
    have B : Measurable b := measurable_const.add sm
    simp only [div_eq_mul_inv,inv_inv]
    exact ((B.pow_const 2).inv.aestronglyMeasurable).add
      ((((aestronglyMeasurable_const.mul am).mul (B.pow_const 3).inv.aestronglyMeasurable).pow 2).mul
        (B.pow_const 2).aestronglyMeasurable)
  have p (x : X) : 0≤F x :=
    (actual_physical_spin_regularizing_weight_pointwise (s x) (a x) D 0 (s0 x) (a0 x) (aD x) le_rfl (s0 x)).1
  have bd (n : ℕ) (x : X) (hx : x∈K n) : F x≤W n := by
    have q := (actual_physical_spin_regularizing_weight_pointwise (s x) (a x) D n
      (s0 x) (a0 x) (aD x) (Nat.cast_nonneg n) hx.1).2
    simpa only [F,W,C,div_eq_mul_inv] using q
  exact actual_tail_annular_summable_budget μ F fm p K Kmeas cover W (fun _=>Vol)
    (fun n=>by dsimp [W]; positivity) vol bd ((actual_spin_regularization_weight_sum.mul_left C).mul_right Vol)

#print axioms actual_physical_spinWeight_derivative
#print axioms actual_physical_spin_regularizing_weight_pointwise
#print axioms actual_spin_regularization_weight_integrable_on_original_end_measure
end
end EMClassification.Tod3.SpinEnd