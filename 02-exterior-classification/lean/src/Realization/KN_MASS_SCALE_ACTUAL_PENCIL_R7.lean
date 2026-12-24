import TOD2_REALIZATION_KN_TRUE_PHYSICAL_MASS_CHART_R2
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_DATA_R13

/-! C30R L5489–L5497. The genuine normalized complex pencil,
including both helicities, is the same two-form after the true
affine mass-units pullback. The mass scale of charge is separate. -/
namespace EMClassification.KNConverse
open Set
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def knMassOrientedPencil (r a x:ℝ) (ε:ℂ) : KTwo :=
  fun i j=>(knNormalizedComplexInv r a x)^2*
    (knWedge (knCot 1) (knEta a x) i j+ε*knWedge (knCot 2) (knXi r a) i j)

def knMassPullWeight (M:ℝ) (i:KIx) : ℝ :=
  if i=0∨i=1 then M⁻¹ else 1

theorem kn_mass_complex_pencil_reciprocal (r a x M:ℝ) (M0:M≠0) :
    knNormalizedComplexInv (r/M) (a/M) x=(M:ℂ)*knNormalizedComplexInv r a x := by
  have m : (M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr M0
  unfold knNormalizedComplexInv
  push_cast
  have E : (r:ℂ)/(M:ℂ)+Complex.I*((a:ℂ)/(M:ℂ))*(x:ℂ)=
      ((r:ℂ)+Complex.I*(a:ℂ)*(x:ℂ))/(M:ℂ) := by field_simp [m]
  rw [E,inv_div,div_eq_mul_inv]

theorem kn_mass_actual_pencil_covectors (r a x M:ℝ) (M0:M≠0) (i:KIx) :
    (knMassPullWeight M i:ℂ)*knCot 1 i=knCot 1 i/(M:ℂ) ∧
    (knMassPullWeight M i:ℂ)*knCot 2 i=knCot 2 i ∧
    (knMassPullWeight M i:ℂ)*knEta (a/M) x i=knEta a x i/(M:ℂ) ∧
    (knMassPullWeight M i:ℂ)*knXi (r/M) (a/M) i=knXi r a i/(M:ℂ)^2 := by
  have m : (M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr M0
  fin_cases i <;>
    simp [knMassPullWeight,knCot,knEta,knXi,div_eq_mul_inv] <;>
    field_simp [m]
  exact ⟨trivial,trivial⟩

theorem kn_mass_full_pencil_two_slot_pull (r a x M:ℝ) (M0:M≠0) (ε:ℂ) (i j:KIx) :
    (knMassPullWeight M i:ℂ)*(knMassPullWeight M j:ℂ)*knMassOrientedPencil (r/M) (a/M) x ε i j=
      knMassOrientedPencil r a x ε i j := by
  have m : (M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr M0
  let w := fun i:KIx=>(knMassPullWeight M i:ℂ)
  obtain ⟨A,B,C,D⟩ := kn_mass_actual_pencil_covectors r a x M M0 i
  obtain ⟨A',B',C',D'⟩ := kn_mass_actual_pencil_covectors r a x M M0 j
  have E : w i*w j*knWedge (knCot 1) (knEta (a/M) x) i j =
      knWedge (knCot 1) (knEta a x) i j/(M:ℂ)^2 := by
    unfold knWedge
    calc
      _=(w i*knCot 1 i)*(w j*knEta (a/M) x j)-
         (w j*knCot 1 j)*(w i*knEta (a/M) x i) := by ring
      _=_ := by
        change ( (knMassPullWeight M i:ℂ)*knCot 1 i)*((knMassPullWeight M j:ℂ)*knEta (a/M) x j)-
          ((knMassPullWeight M j:ℂ)*knCot 1 j)*((knMassPullWeight M i:ℂ)*knEta (a/M) x i)=_
        rw [A,A',C,C']
        field_simp [m]
  have X : w i*w j*knWedge (knCot 2) (knXi (r/M) (a/M)) i j =
      knWedge (knCot 2) (knXi r a) i j/(M:ℂ)^2 := by
    unfold knWedge
    calc
      _=(w i*knCot 2 i)*(w j*knXi (r/M) (a/M) j)-
         (w j*knCot 2 j)*(w i*knXi (r/M) (a/M) i) := by ring
      _=_ := by
        change ( (knMassPullWeight M i:ℂ)*knCot 2 i)*((knMassPullWeight M j:ℂ)*knXi (r/M) (a/M) j)-
          ((knMassPullWeight M j:ℂ)*knCot 2 j)*((knMassPullWeight M i:ℂ)*knXi (r/M) (a/M) i)=_
        rw [B,B',D,D']
        field_simp [m]
  let U := knNormalizedComplexInv r a x
  change w i*w j*knMassOrientedPencil (r/M) (a/M) x ε i j=_
  unfold knMassOrientedPencil
  rw [kn_mass_complex_pencil_reciprocal r a x M M0]
  calc
    _=((M:ℂ)*U)^2*(w i*w j*knWedge (knCot 1) (knEta (a/M) x) i j+
         ε*(w i*w j*knWedge (knCot 2) (knXi (r/M) (a/M)) i j)) := by
       unfold U
       ring
    _=_ := by
      rw [E,X]
      unfold U
      field_simp [m]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_mass_complex_pencil_reciprocal
#print axioms EMClassification.KNConverse.kn_mass_actual_pencil_covectors
#print axioms EMClassification.KNConverse.kn_mass_full_pencil_two_slot_pull
