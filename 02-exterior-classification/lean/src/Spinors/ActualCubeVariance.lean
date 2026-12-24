import integration_tod3.SpinCellPoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Original cube averaging: the whole-chart average is exactly
controlled by the true two-point variation. The three-axis path
estimate invokes the genuinely proved one-cell oscillation in
each direction and supplies the positive mixed product terms. -/
namespace EMClassification.Tod3.SpinCompactness

open Set MeasureTheory

noncomputable section

theorem actual_three_axis_two_point_difference
    {f fx fy fz : ℝ→ℝ→ℝ→ℝ} {a b c d e g : ℝ}
    (cx : ∀ y z, Continuous (fun t=>fx t y z))
    (cy : ∀ x z, Continuous (fun t=>fy x t z))
    (cz : ∀ x y, Continuous (fun t=>fz x y t))
    (dx : ∀ x y z,HasDerivAt (fun t=>f t y z) (fx x y z) x)
    (dy : ∀ x y z,HasDerivAt (fun t=>f x t z) (fy x y z) y)
    (dz : ∀ x y z,HasDerivAt (fun t=>f x y t) (fz x y z) z)
    {x x' y y' z z' : ℝ} (hx : x∈Icc a b) (hx' : x'∈Icc a b)
    (hy : y∈Icc c d) (hy' : y'∈Icc c d) (hz : z∈Icc e g) (hz' : z'∈Icc e g) :
    (f x y z-f x' y' z')^2 ≤
      3*((b-a)*(∫ t in Ioc a b,(fx t y z)^2)+
        (d-c)*(∫ t in Ioc c d,(fy x' t z)^2)+
        (g-e)*(∫ t in Ioc e g,(fz x' y' t)^2)) := by
  have p := actual_cell_oscillation (cx y z) (fun t=>dx t y z) hx hx'
  have q := actual_cell_oscillation (cy x' z) (fun t=>dy x' t z) hy hy'
  have r := actual_cell_oscillation (cz x' y') (fun t=>dz x' y' t) hz hz'
  let A := f x y z-f x' y z
  let B := f x' y z-f x' y' z
  let C := f x' y' z-f x' y' z'
  have ne : f x y z-f x' y' z'=A+B+C := by unfold A B C; ring
  have h : (A+B+C)^2≤3*(A^2+B^2+C^2) := by
    nlinarith only [sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C)]
  rw [ne]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add p q) r) (by norm_num))

theorem actual_centered_average_variance {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X→ℝ}
    (m : 0<μ.real univ) (fi : Integrable f μ) (f₂ : Integrable (fun x=>f x^2) μ) :
    let mean := (∫ x,f x ∂μ)/μ.real univ
    (∫ x,(f x-mean)^2 ∂μ) =
       (∫ x,∫ y,(f x-f y)^2 ∂μ ∂μ)/(2*μ.real univ) := by
  dsimp only
  let W := μ.real univ
  let I := ∫ x,f x ∂μ
  let S := ∫ x,f x^2 ∂μ
  have row (t : ℝ) : (∫ y,(t-f y)^2 ∂μ)=t^2*W-2*t*I+S := by
    have tf : Integrable (fun y=>(2*t)*f y) μ := fi.const_mul (2*t)
    have sq : (fun y => (t-f y)^2)=(fun y=>(t^2-(2*t)*f y)+f y^2) := by
      funext y
      ring
    have intA : Integrable (fun y=>t^2-(2*t)*f y) μ := (integrable_const _).sub tf
    rw [sq,integral_add intA f₂,integral_sub (integrable_const (t^2)) tf,integral_const_mul,integral_const]
    change W*t^2 - 2*t*I + S=_ 
    ring
  have inner : (fun x=>∫ y,(f x-f y)^2 ∂μ)=(fun x=>W*f x^2-(2*I)*f x+S) := by
    funext x
    rw [row]
    ring
  have lhs : (fun x => (f x-I/W)^2)=(fun x=>f x^2-(2*(I/W))*f x+(I/W)^2) := by
    funext x
    ring
  have intL : Integrable (fun x=>f x^2-(2*(I/W))*f x) μ :=
    f₂.sub (fi.const_mul _)
  have intR : Integrable (fun x=>W*f x^2-(2*I)*f x) μ :=
    (f₂.const_mul _).sub (fi.const_mul _)
  change (∫ x,(f x-I/W)^2 ∂μ)=(∫ x,∫ y,(f x-f y)^2 ∂μ ∂μ)/(2*W)
  rw [inner,lhs,integral_add intL (integrable_const _),integral_sub f₂ (fi.const_mul _),
    integral_add intR (integrable_const _),integral_sub (f₂.const_mul _) (fi.const_mul _)]
  simp only [integral_const_mul,integral_const,smul_eq_mul]
  change S-2*(I/W)*I+W*(I/W)^2=(W*S-2*I*I+W*S)/(2*W)
  have wn : W≠0 := m.ne'
  field_simp [wn]
  ring

#print axioms actual_three_axis_two_point_difference
#print axioms actual_centered_average_variance

end
end EMClassification.Tod3.SpinCompactness
