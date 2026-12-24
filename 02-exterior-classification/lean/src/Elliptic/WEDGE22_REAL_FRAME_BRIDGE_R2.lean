import integration_tod3.StationaryActualDualAlgebra
import integration_tod3.StationaryRankPullback

/-! A pointwise complex four-form vanishing in an orthonormal frame
vanishes after the actual arbitrary frame map. All four slots are
retained, and no use of a real time leg for the Killing field. -/
namespace EMClassification.Tod4
open Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

local notation "CV" => Tod3.StationaryTransform.One
local notation "CF" => Tod3.StationaryTransform.Two

def complexAxis (i : Ix) : CV := Pi.single i 1

def twoOnVectors (F : CF) (u v : CV) : ℂ :=
  ∑ a : Ix, ∑ b : Ix, u a*v b*F a b

theorem twoOnVectors_add_left (F : CF) (u v w : CV) :
    twoOnVectors F (u+v) w = twoOnVectors F u w + twoOnVectors F v w := by
  unfold twoOnVectors
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Pi.add_apply]
  ring

theorem twoOnVectors_add_right (F : CF) (u v w : CV) :
    twoOnVectors F u (v+w) = twoOnVectors F u v + twoOnVectors F u w := by
  unfold twoOnVectors
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Pi.add_apply]
  ring

theorem twoOnVectors_smul_left (F : CF) (r : ℂ) (u v : CV) :
    twoOnVectors F (r • u) v = r*twoOnVectors F u v := by
  unfold twoOnVectors
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Pi.smul_apply,smul_eq_mul]
  ring

theorem twoOnVectors_smul_right (F : CF) (r : ℂ) (u v : CV) :
    twoOnVectors F u (r • v) = r*twoOnVectors F u v := by
  unfold twoOnVectors
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Pi.smul_apply,smul_eq_mul]
  ring

theorem twoOnVectors_axes (F : CF) (i j : Ix) :
    twoOnVectors F (complexAxis i) (complexAxis j) = F i j := by
  classical
  unfold twoOnVectors complexAxis
  simp [Pi.single_apply,ite_mul, mul_ite]

def fourWedgeOnVectors (A B : CF) (u v w z : CV) : ℂ :=
  twoOnVectors A u v*twoOnVectors B w z-twoOnVectors A u w*twoOnVectors B v z+
  twoOnVectors A u z*twoOnVectors B v w+twoOnVectors A w z*twoOnVectors B u v-
  twoOnVectors A v z*twoOnVectors B u w+twoOnVectors A v w*twoOnVectors B u z

def fourWedgeLinFirst (A B : CF) (v w z : CV) : CV →ₗ[ℂ] ℂ where
  toFun u := fourWedgeOnVectors A B u v w z
  map_add' u r := by
    simp only [fourWedgeOnVectors,twoOnVectors_add_left]
    ring
  map_smul' s u := by
    simp only [fourWedgeOnVectors,twoOnVectors_smul_left, RingHom.id_apply,smul_eq_mul]
    ring

def fourWedgeLinSecond (A B : CF) (u w z : CV) : CV →ₗ[ℂ] ℂ where
  toFun v := fourWedgeOnVectors A B u v w z
  map_add' v r := by
    simp only [fourWedgeOnVectors,twoOnVectors_add_left,twoOnVectors_add_right]
    ring
  map_smul' s v := by
    simp only [fourWedgeOnVectors,twoOnVectors_smul_left,twoOnVectors_smul_right,
      RingHom.id_apply,smul_eq_mul]
    ring

def fourWedgeLinThird (A B : CF) (u v z : CV) : CV →ₗ[ℂ] ℂ where
  toFun w := fourWedgeOnVectors A B u v w z
  map_add' w r := by
    simp only [fourWedgeOnVectors,twoOnVectors_add_left,twoOnVectors_add_right]
    ring
  map_smul' s w := by
    simp only [fourWedgeOnVectors,twoOnVectors_smul_left,twoOnVectors_smul_right,
      RingHom.id_apply,smul_eq_mul]
    ring

def fourWedgeLinFourth (A B : CF) (u v w : CV) : CV →ₗ[ℂ] ℂ where
  toFun z := fourWedgeOnVectors A B u v w z
  map_add' z r := by
    simp only [fourWedgeOnVectors,twoOnVectors_add_right]
    ring
  map_smul' s z := by
    simp only [fourWedgeOnVectors,twoOnVectors_smul_right, RingHom.id_apply,smul_eq_mul]
    ring

theorem complexAxes_expand (u : CV) : (∑ a : Ix, u a • complexAxis a) = u := by
  funext a
  classical
  simp [complexAxis,Pi.single_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mul_ite]

theorem evalComplexAxis_expand (L : CV →ₗ[ℂ] ℂ) (u : CV) :
    L u = ∑ a : Ix, u a * L (complexAxis a) := by
  calc
    _ = L (∑ a : Ix, u a • complexAxis a) := congrArg L (complexAxes_expand u).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

theorem fourWedgeOnVectors_axes (A B : CF) (a b c d : Ix) :
    fourWedgeOnVectors A B (complexAxis a) (complexAxis b) (complexAxis c) (complexAxis d) =
      wedge22 A B a b c d := by
  simp only [fourWedgeOnVectors,twoOnVectors_axes,wedge22]

theorem wedge22_zero_in_any_coordinates (A B J : CF) (hZero : wedge22 A B = 0) :
    wedge22 (pullActualTwo J A) (pullActualTwo J B) = 0 := by
  funext a b c d
  let u (i : Ix) : CV := fun p => J p i
  change fourWedgeOnVectors A B (u a) (u b) (u c) (u d) = 0
  have h₁ (u v w z : CV) :
      fourWedgeOnVectors A B u v w z =
        ∑ i : Ix, u i * fourWedgeOnVectors A B (complexAxis i) v w z :=
    evalComplexAxis_expand (fourWedgeLinFirst A B v w z) u
  have h₂ (u v w z : CV) :
      fourWedgeOnVectors A B u v w z =
        ∑ j : Ix, v j * fourWedgeOnVectors A B u (complexAxis j) w z :=
    evalComplexAxis_expand (fourWedgeLinSecond A B u w z) v
  have h₃ (u v w z : CV) :
      fourWedgeOnVectors A B u v w z =
        ∑ k : Ix, w k * fourWedgeOnVectors A B u v (complexAxis k) z :=
    evalComplexAxis_expand (fourWedgeLinThird A B u v z) w
  have h₄ (u v w z : CV) :
      fourWedgeOnVectors A B u v w z =
        ∑ l : Ix, z l * fourWedgeOnVectors A B u v w (complexAxis l) :=
    evalComplexAxis_expand (fourWedgeLinFourth A B u v w) z
  rw [h₁]
  apply Finset.sum_eq_zero
  intro i _
  rw [h₂,mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro j _
  rw [h₃,mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro k _
  rw [h₄,mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro l _
  rw [fourWedgeOnVectors_axes,hZero,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,mul_zero]

theorem original_opposite_eigenspaces_transport (e f : Electric) (J : CF) :
    wedge22 (pullActualTwo J (antiSelfDual e)) (pullActualTwo J (selfDual f)) = 0 :=
  wedge22_zero_in_any_coordinates _ _ J (actual_opposite_eigenspaces_wedge e f)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.wedge22_zero_in_any_coordinates
#print axioms EMClassification.Tod4.original_opposite_eigenspaces_transport