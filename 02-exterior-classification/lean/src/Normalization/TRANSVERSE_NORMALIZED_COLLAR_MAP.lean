import TOD2_NORM_PHYSICAL_COLLAR_COMPLEX_PRIMITIVE
import TOD2_NORM_ORIGINAL_TRUE_TRANSVERSE_RADIUS_R2
import Mathlib.Tactic.FunProp

/-! Widen the natural open transverse collar proportionally to
the true physical radius; in a convex normalized domain the
same physical point has height Z+v(x)+τR(x). The radius never
falls into the interior and all slots are still referred to
the very same graph x↦(x,Z+v(x)). -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2100000

def normPhysicalTransverseCollarPoint (Z : ℝ) (v : NormPlane→ℝ)
    (a : NormTransverseCylinder) : SpaceModel :=
  a.2.1 • endUnitAxis (0:Ix3)+a.2.2 • endUnitAxis (1:Ix3)+
    (Z+v a.2+a.1*normTransverseRadius Z a.2) • endUnitAxis (2:Ix3)

theorem norm_physical_transverse_collar_point_exact_radius
    (Z : ℝ) (v : NormPlane→ℝ) (a : NormTransverseCylinder) :
    ‖normPhysicalTransverseCollarPoint Z v a‖=
      normTransverseRadius (Z+v a.2+a.1*normTransverseRadius Z a.2) a.2 := by
  let b := normPhysicalTransverseCollarPoint Z v a
  let r := normTransverseRadius (Z+v a.2+a.1*normTransverseRadius Z a.2) a.2
  have eq₀ : b 0=a.2.1 := by simp [b,normPhysicalTransverseCollarPoint,endUnitAxis]
  have eq₁ : b 1=a.2.2 := by simp [b,normPhysicalTransverseCollarPoint,endUnitAxis]
  have eq₂ : b 2=Z+v a.2+a.1*normTransverseRadius Z a.2 := by
    simp [b,normPhysicalTransverseCollarPoint,endUnitAxis]
  have H : ‖b‖^2=r^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,eq₀,eq₁,eq₂]
    unfold r normTransverseRadius
    rw [Real.sq_sqrt (by positivity)]
    ring
  have p : 0≤r := Real.sqrt_nonneg _
  exact le_antisymm (le_of_sq_le_sq H.le p) (le_of_sq_le_sq H.ge (norm_nonneg _))

theorem norm_physical_normalized_collar_stays_far
    (Z : ℝ) (hZ : 0<Z) (v : NormPlane→ℝ) (a : NormTransverseCylinder)
    (hG : ∀x,|v x|≤normTransverseRadius Z x/4)
    (ha : a∈normOriginalTransverseUnitCollar (1/4)) :
    Z/2≤‖normPhysicalTransverseCollarPoint Z v a‖ ∧
    (normTransverseRadius Z a.2)/2≤‖normPhysicalTransverseCollarPoint Z v a‖ ∧
    ‖normPhysicalTransverseCollarPoint Z v a‖≤(3/2)*normTransverseRadius Z a.2 := by
  let R := normTransverseRadius Z a.2
  have R0 : 0<R := norm_transverse_radius_positive Z hZ a.2
  have h : |a.1|≤(1/4:ℝ) := abs_le.mpr ⟨ha.1.le,ha.2.le⟩
  have u : |v a.2+a.1*R|≤R/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos R0]
    have q := mul_le_mul_of_nonneg_right h R0.le
    linarith only [hG a.2,q]
  have Q := norm_original_transverse_physical_radial_strip Z a.2 1 (v a.2+a.1*R)
  have strips := Q (by simpa only [one_smul] using u)
  simp only [one_smul] at strips
  rw [norm_physical_transverse_collar_point_exact_radius]
  have C : Z≤R := by
    unfold R normTransverseRadius
    apply (Real.le_sqrt hZ.le (by positivity)).mpr
    nlinarith only [sq_nonneg a.2.1,sq_nonneg a.2.2]
  refine ⟨?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_right C (by norm_num)).trans (by simpa only [add_assoc,R] using strips.1)
  · simpa only [add_assoc,R] using strips.1
  · simpa only [add_assoc,R] using strips.2

theorem norm_physical_transverse_collar_point_CTop
    (Z : ℝ) (hZ : 0<Z) (v : NormPlane→ℝ) (a : NormTransverseCylinder)
    (hv : ContDiffAt ℝ ∞ v a.2) :
    ContDiffAt ℝ ∞ (normPhysicalTransverseCollarPoint Z v) a := by
  have U : ContDiffAt ℝ ∞ (fun x:NormPlane=>normTransverseRadius Z x) a.2 := by
    unfold normTransverseRadius
    apply ContDiffAt.sqrt
    · fun_prop
    · nlinarith only [sq_pos_of_pos hZ,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have B : ContDiffAt ℝ ∞ (fun z:NormTransverseCylinder=>z.1*normTransverseRadius Z z.2) a :=
    contDiffAt_fst.mul (U.comp a contDiffAt_snd)
  have height : ContDiffAt ℝ ∞ (fun z=>Z+v z.2+z.1*normTransverseRadius Z z.2) a :=
    (contDiffAt_const.add (hv.comp a contDiffAt_snd)).add B
  unfold normPhysicalTransverseCollarPoint
  exact (((contDiffAt_fst.comp a contDiffAt_snd).smul contDiffAt_const).add
    ((contDiffAt_snd.comp a contDiffAt_snd).smul contDiffAt_const)).add
    (height.smul contDiffAt_const)

end
end EMClassification
#print axioms EMClassification.norm_physical_transverse_collar_point_exact_radius
#print axioms EMClassification.norm_physical_normalized_collar_stays_far
#print axioms EMClassification.norm_physical_transverse_collar_point_CTop

