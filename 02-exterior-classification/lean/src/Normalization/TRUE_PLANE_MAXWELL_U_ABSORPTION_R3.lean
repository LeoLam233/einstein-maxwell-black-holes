import TOD2_NORM_TRANSVERSE_MAXWELL_ENERGY_R3
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Convert a pointwise helicity defect estimate into the
same actual plane's U≤C ε(P+a). The square norm equality
comes from the one physical twist Green identity. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxRecDepth 4450
set_option maxHeartbeats 2900000

theorem norm_same_actual_plane_U_pays_P_and_radial_error
    (φ : NormPlane→ℂ) (P a : NormPlane→ℝ) (c ε : ℝ) (c0 : 0≤c) (e0 : 0≤ε)
    (small : 8*(c*ε)^2≤1)
    (pa : Integrable (fun x=>P x^2)) (aa : Integrable (fun x=>a x^2))
    (p1 : Integrable (fun x=>Complex.normSq (normTransversePhi₁ φ x)))
    (p2 : Integrable (fun x=>Complex.normSq (normTransversePhi₂ φ x)))
    (pn : Integrable (fun x=>Complex.normSq (normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x)))
    (equal : (∫x,Complex.normSq (normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x))=
      (∫x,Complex.normSq (normTransversePhi₁ φ x))+(∫x,Complex.normSq (normTransversePhi₂ φ x)))
    (price : ∀x,‖normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x‖≤
      c*ε*(|P x|+|a x|+‖normTransversePhi₁ φ x‖+‖normTransversePhi₂ φ x‖)) :
    let U₂ := (∫x,Complex.normSq (normTransversePhi₁ φ x))+(∫x,Complex.normSq (normTransversePhi₂ φ x))
    Real.sqrt U₂≤3*c*ε*(Real.sqrt (∫x,P x^2)+Real.sqrt (∫x,a x^2)) := by
  intro U₂
  let p := ∫x,P x^2
  let a₂ := ∫x,a x^2
  let D := fun x=>Complex.normSq (normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x)
  let L := fun x=>((P x)^2+(a x)^2)+
    (Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x))
  let K := 4*(c*ε)^2
  have exactSquare (x:NormPlane) : D x≤K*L x := by
    let w := ‖normTransversePhi₁ φ x‖
    let z := ‖normTransversePhi₂ φ x‖
    have CS : (|P x|+|a x|+w+z)^2≤4*((P x)^2+(a x)^2+w^2+z^2) := by
      nlinarith only [sq_abs (P x),sq_abs (a x),sq_nonneg (|P x|-|a x|),
        sq_nonneg (|P x|-w),sq_nonneg (|P x|-z),sq_nonneg (|a x|-w),sq_nonneg (|a x|-z),sq_nonneg (w-z)]
    have H := pow_le_pow_left₀ (norm_nonneg _) (price x) 2
    unfold D
    rw [←Complex.sq_norm]
    refine H.trans ?_
    change (c*ε*(|P x|+|a x|+w+z))^2≤K*L x
    rw [mul_pow]
    have T := mul_le_mul_of_nonneg_left CS (sq_nonneg (c*ε))
    refine T.trans_eq ?_
    unfold K L w z
    rw [Complex.sq_norm,Complex.sq_norm]
    ring
  have L_int : Integrable L := (pa.add aa).add (p1.add p2)
  have bound : U₂≤K*(p+a₂+U₂) := by
    have t := integral_mono pn (L_int.const_mul K) exactSquare
    rw [integral_const_mul] at t
    change (∫x,D x)≤K*(∫x,L x) at t
    change _=U₂ at equal
    rw [equal] at t
    let P₁ := fun x=>P x^2
    let A₁ := fun x=>a x^2
    let D₁ := fun x=>Complex.normSq (normTransversePhi₁ φ x)
    let D₂ := fun x=>Complex.normSq (normTransversePhi₂ φ x)
    have V : (∫x,L x)=p+a₂+U₂ := calc
      _=(∫x,P₁ x+A₁ x)+(∫x,D₁ x+D₂ x) := integral_add (pa.add aa) (p1.add p2)
      _=p+a₂+U₂ := congrArg₂ (·+·) (integral_add pa aa) (integral_add p1 p2)
    exact V ▸ t
  have U0 : 0≤U₂ := add_nonneg
    (integral_nonneg (fun _=>Complex.normSq_nonneg _))
    (integral_nonneg (fun _=>Complex.normSq_nonneg _))
  have p0 : 0≤p := integral_nonneg (fun _=>sq_nonneg _)
  have a0 : 0≤a₂ := integral_nonneg (fun _=>sq_nonneg _)
  have Ubd : U₂≤8*(c*ε)^2*(p+a₂) := by
    have s := mul_le_mul_of_nonneg_right small U0
    dsimp [K] at bound
    nlinarith only [s,bound]
  change Real.sqrt U₂≤3*c*ε*(Real.sqrt p+Real.sqrt a₂)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt U0]
  have G : (Real.sqrt p+Real.sqrt a₂)^2≥p+a₂ := by
    rw [add_sq,Real.sq_sqrt p0,Real.sq_sqrt a0]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg a₂)]
  have T := mul_le_mul_of_nonneg_left G (sq_nonneg (c*ε))
  have S := mul_nonneg (sq_nonneg (c*ε)) (add_nonneg p0 a0)
  nlinarith only [Ubd,T,S]

end
end EMClassification
#print axioms EMClassification.norm_same_actual_plane_U_pays_P_and_radial_error
