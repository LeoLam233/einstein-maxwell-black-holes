import TOD2_NORM_WEIGHTED_HOLDER_GEOMETRIC_SOURCE_LIMIT
import TOD2_NORM_HARMONIC_NEWTON_ANCHORED_WHOLE_VALUE_R4

/-! Multiplication in the C30R scaled Hölder weights.
The spatial coefficient defect loses no derivatives. A first-order
coefficient pays one extra power of radius, exactly as required. -/
namespace EMClassification
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

def normHarmonicRadius (x:SpaceModel) : ℝ := 1+‖x‖
def normHarmonicPower (p:ℝ) (x:SpaceModel) : ℝ := (normHarmonicRadius x)^(-p)
def normHarmonicPairPower (p η:ℝ) (x y:SpaceModel) : ℝ :=
  let s := min (normHarmonicRadius x) (normHarmonicRadius y)
  s^(-p)*min 1 ((‖x-y‖/s)^η)
abbrev NormHarmonicSourcePrice (p η A:ℝ) (f:SpaceModel→ℝ) :=
  normWeightedHolderSource (normHarmonicPower p) (normHarmonicPairPower p η) A f

theorem norm_harmonic_radius_positive (x:SpaceModel) : 0<normHarmonicRadius x := by
  unfold normHarmonicRadius
  positivity

theorem norm_harmonic_weight_source_sums
    {ι:Type*} (f:ι→SpaceModel→ℝ) (S:Finset ι) (p η:ℝ) (A:ι→ℝ)
    (B:∀i∈S,NormHarmonicSourcePrice p η (A i) (f i)) :
    NormHarmonicSourcePrice p η (∑ i∈S,A i) (fun x=>∑ i∈S,f i x) := by
  constructor
  · intro x
    rw [Finset.sum_mul]
    exact (by simpa only [Real.norm_eq_abs] using (norm_sum_le (s:=S) (f:=fun i=>f i x)) :
      |∑ i∈S,f i x|≤∑ i∈S,|f i x|).trans
      (Finset.sum_le_sum fun i hi=>(B i hi).1 x)
  · intro x y
    rw [←Finset.sum_sub_distrib,Finset.sum_mul]
    exact (by simpa only [Real.norm_eq_abs] using (norm_sum_le (s:=S) (f:=fun i=>f i x-f i y)) :
      |∑ i∈S,(f i x-f i y)|≤∑ i∈S,|f i x-f i y|).trans
      (Finset.sum_le_sum fun i hi=>(B i hi).2 x y)

theorem norm_harmonic_weight_source_mul
    (f g:SpaceModel→ℝ) (p q η A B:ℝ)
    (p0:0≤p) (q0:0≤q) (A0:0≤A) (B0:0≤B)
    (F:NormHarmonicSourcePrice p η A f) (G:NormHarmonicSourcePrice q η B g) :
    NormHarmonicSourcePrice (p+q) η (2*A*B) (fun x=>f x*g x) := by
  constructor
  · intro x
    have P := norm_harmonic_radius_positive x
    rw [abs_mul]
    calc
      _≤(A*normHarmonicPower p x)*(B*normHarmonicPower q x) :=
        mul_le_mul (F.1 x) (G.1 x) (abs_nonneg _) (by unfold normHarmonicPower;positivity)
      _=A*B*normHarmonicPower (p+q) x := by
        unfold normHarmonicPower
        rw [show -(p+q)= -p + -q by ring,Real.rpow_add P]
        ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_right _ (by unfold normHarmonicPower;positivity)
        nlinarith only [mul_nonneg A0 B0]
  · intro x y
    let ρ := min (normHarmonicRadius x) (normHarmonicRadius y)
    let h := min (1:ℝ) ((‖x-y‖/ρ)^η)
    have ρ0 : 0<ρ := lt_min (norm_harmonic_radius_positive x) (norm_harmonic_radius_positive y)
    have h0 : 0≤h := by unfold h;exact le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    have xw : normHarmonicPower p x≤ρ^(-p) :=
      Real.rpow_le_rpow_of_nonpos ρ0 (min_le_left _ _) (neg_nonpos.mpr p0)
    have yw : normHarmonicPower q y≤ρ^(-q) :=
      Real.rpow_le_rpow_of_nonpos ρ0 (min_le_right _ _) (neg_nonpos.mpr q0)
    have Fx := (F.1 x).trans (mul_le_mul_of_nonneg_left xw A0)
    have Gy := (G.1 y).trans (mul_le_mul_of_nonneg_left yw B0)
    have Fxy := F.2 x y
    have Gxy := G.2 x y
    change |f x-f y|≤A*(ρ^(-p)*h) at Fxy
    change |g x-g y|≤B*(ρ^(-q)*h) at Gxy
    rw [show f x*g x-f y*g y=f x*(g x-g y)+(f x-f y)*g y by ring]
    calc
      _≤|f x*(g x-g y)|+|(f x-f y)*g y| := abs_add_le _ _
      _≤(A*ρ^(-p))*(B*(ρ^(-q)*h))+(A*(ρ^(-p)*h))*(B*ρ^(-q)) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul Fx Gxy (abs_nonneg _) (by positivity))
          (mul_le_mul Fxy Gy (abs_nonneg _) (by positivity))
      _=(2*A*B)*normHarmonicPairPower (p+q) η x y := by
        change _=(2*A*B)*(ρ^(-(p+q))*h)
        rw [show -(p+q)= -p + -q by ring,Real.rpow_add ρ0]
        ring

end
end EMClassification
#print axioms EMClassification.norm_harmonic_weight_source_sums
#print axioms EMClassification.norm_harmonic_weight_source_mul
