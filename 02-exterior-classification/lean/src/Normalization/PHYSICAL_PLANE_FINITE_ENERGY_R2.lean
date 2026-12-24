import TOD2_NORM_TRANSVERSE_PHYSICAL_WEIGHT_INTEGRABLE_R2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Integrate a finite sum of same-plane pointwise prices.
This is the elementary finite Cauchy completion of the seven
mixed twist terms: no new product or L² assumption on the sum. -/
namespace EMClassification
open Set Filter MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1600000

def normPhysicalPlaneL2 (f : NormPlane→ℝ) : ℝ := Real.sqrt (∫x,f x^2)

theorem norm_physical_plane_l2_nonneg (f : NormPlane→ℝ) : 0≤normPhysicalPlaneL2 f := Real.sqrt_nonneg _

theorem norm_physical_plane_l2_sq (f : NormPlane→ℝ) :
    (normPhysicalPlaneL2 f)^2=∫x,f x^2 :=
  Real.sq_sqrt (integral_nonneg (fun x=>sq_nonneg (f x)))

theorem norm_physical_plane_finite_price {ι : Type*} [Fintype ι]
    (f : ι→NormPlane→ℝ) (c : ι→ℝ) (g : NormPlane→ℝ)
    (hc : ∀i,0≤c i) (gi : AEStronglyMeasurable g volume)
    (fi : ∀i,Integrable (fun x=>(f i x)^2))
    (price : ∀x,|g x|≤∑i,c i*|f i x|) :
    Integrable (fun x=>(g x)^2) ∧
      normPhysicalPlaneL2 g≤Real.sqrt (Fintype.card ι)*
        (∑i,c i*normPhysicalPlaneL2 (f i)) := by
  classical
  let N := (Fintype.card ι:ℝ)
  let W := fun x:NormPlane=>N*(∑i,c i^2*(f i x)^2)
  have E (x : NormPlane) : (g x)^2≤W x := by
    have C := sq_sum_le_card_mul_sum_sq (s:=(Finset.univ:Finset ι)) (f:=fun i=>c i*|f i x|)
    simp only [Finset.card_univ,mul_pow,sq_abs] at C
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (price x) 2).trans C
  have S : Integrable (fun x:NormPlane=>∑i,c i^2*(f i x)^2) :=
    integrable_finsetSum _ (fun i _=>(fi i).const_mul (c i^2))
  have M : Integrable W := S.const_mul N
  have I : Integrable (fun x=>(g x)^2) := M.mono' (gi.pow 2)
    (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using E x)
  have Q := integral_mono I M E
  unfold W at Q
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>(fi i).const_mul (c i^2))] at Q
  simp only [integral_const_mul,←norm_physical_plane_l2_sq] at Q
  have X := Finset.sum_sq_le_sq_sum_of_nonneg
    (s:=(Finset.univ:Finset ι)) (f:=fun i=>c i*normPhysicalPlaneL2 (f i))
    (fun i _=>mul_nonneg (hc i) (norm_physical_plane_l2_nonneg _))
  simp only [mul_pow] at X
  have N0 : 0≤N := Nat.cast_nonneg _
  have V := Q.trans (mul_le_mul_of_nonneg_left X N0)
  rw [←Real.sq_sqrt N0,←mul_pow] at V
  have B : 0≤Real.sqrt N*(∑i,c i*normPhysicalPlaneL2 (f i)) :=
    mul_nonneg (Real.sqrt_nonneg N) (Finset.sum_nonneg
      (fun i _=>mul_nonneg (hc i) (norm_physical_plane_l2_nonneg _)))
  exact ⟨I,le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) B V⟩

end
end EMClassification
#print axioms EMClassification.norm_physical_plane_finite_price

