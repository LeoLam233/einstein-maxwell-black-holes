import TOD2_CORNER_GNC_ACTUAL_NULL_SCREEN_NATIVE_HODGE_R3
import TOD2_CORNER_GNC_ACTUAL_NULL_SCREEN_LORENTZ_SQUARE_R7
import TOD4_ACTUAL_HODGE_EIGEN_WEDGE_R6
import TOD4_FIXED_CHART_STATIONARY_HODGE_R2

/-! The original two opposite complex cut eigenspaces read straight
from the same physical real field and its actual Hodge dual. -/
namespace EMClassification.WedgeEdge
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncNullCutComplexStar (p q s:ℝ) : (Fin 2→ℂ)→ₗ[ℂ](Fin 2→ℂ) where
  toFun U := ((Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s : ℝ):ℂ) •
    ![(q:ℂ)*U 0-(p:ℂ)*U 1,(s:ℂ)*U 0-(q:ℂ)*U 1]
  map_add' U V := by
    funext i
    fin_cases i <;> simp [mul_add] <;> ring
  map_smul' r U := by
    funext i
    fin_cases i <;> simp <;> ring

theorem gnc_actual_complex_cut_star_re_im (p q s:ℝ) (X:Fin 2→ℂ) (i:Fin 2) :
    (gncNullCutComplexStar p q s X i).re=
      gncNullCutStar p q s (fun j=>(X j).re) i ∧
    (gncNullCutComplexStar p q s X i).im=
      gncNullCutStar p q s (fun j=>(X j).im) i := by
  fin_cases i <;>
    simp [gncNullCutComplexStar,gncNullCutStar,Complex.mul_re,Complex.mul_im]

theorem gnc_actual_same_field_complex_nonorthogonal_helicities
    (p q s:ℝ) (P:0<p) (D:0<gncScreenDet p q s) (F:GMat)
    (A:∀i j:GIx,F j i= -F i j) :
    let g := gncMetricMat 0 0 0 p q s
    let H := physicalPointDual g F 1
    let Z := complexPhysicalPair F H
    let J := ![Z 1 2,Z 1 3]
    let Y := ![Z 0 2,Z 0 3]
    gncNullCutComplexStar p q s J=Complex.I • J ∧
      gncNullCutComplexStar p q s Y=(-Complex.I) • Y ∧
      Z 0 1=Complex.I*((Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s:ℝ):ℂ)*Z 2 3 := by
  let g := gncMetricMat 0 0 0 p q s
  let H := physicalPointDual g F 1
  let Z := complexPhysicalPair F H
  let J := ![Z 1 2,Z 1 3]
  let Y := ![Z 0 2,Z 0 3]
  have ha (i j:GIx) : H j i= -H i j := by
    let g₀ : SpaceTimeModel→GMat := fun _=>g
    let F₀ : SpaceTimeModel→GMat := fun _=>F
    have Q := writtenFixedHodge_skew g₀ F₀ 1 0 j i
    rw [show writtenFixedHodge g₀ F₀ 1 0=H from writtenFixedHodge_eq_physical g₀ F₀ 1 0] at Q
    exact Q
  have double : physicalPointDual g H 1= -F :=
    gnc_actual_null_screen_double_Hodge p q s P D F (fun i j=>A j i)
  obtain ⟨J0,J1,Y0,Y1,E⟩ := gnc_actual_written_null_physical_Hodge_reads_screen p q s D F A
  have K := gnc_actual_written_null_physical_Hodge_reads_screen p q s D H ha
  dsimp only at K
  rw [double] at K
  obtain ⟨J0',J1',Y0',Y1',E'⟩ := K
  change H 1 2= _ at J0
  change H 1 3= _ at J1
  change H 0 2= _ at Y0
  change H 0 3= _ at Y1
  change H 0 1= _ at E
  change -(F 1 2)=_ at J0'
  change -(F 1 3)=_ at J1'
  change -(F 0 2)=_ at Y0'
  change -(F 0 3)=_ at Y1'
  change -(F 0 1)=_ at E'
  have JR : (fun a=>(J a).re)=![F 1 2,F 1 3] := by
    funext a
    fin_cases a <;> simp [J,Z,complexPhysicalPair,Complex.mul_re]
  have JI : (fun a=>(J a).im)=![H 1 2,H 1 3] := by
    funext a
    fin_cases a <;> simp [J,Z,complexPhysicalPair,Complex.mul_im]
  have YR : (fun a=>(Y a).re)=![F 0 2,F 0 3] := by
    funext a
    fin_cases a <;> simp [Y,Z,complexPhysicalPair,Complex.mul_re]
  have YI : (fun a=>(Y a).im)=![H 0 2,H 0 3] := by
    funext a
    fin_cases a <;> simp [Y,Z,complexPhysicalPair,Complex.mul_im]
  change gncNullCutComplexStar p q s J=Complex.I • J ∧
    gncNullCutComplexStar p q s Y=(-Complex.I) • Y ∧ _
  refine ⟨?_,?_,?_⟩
  · funext i
    apply Complex.ext
    · have L := (gnc_actual_complex_cut_star_re_im p q s J i).1
      rw [L,JR]
      fin_cases i <;>
        simp [J,Z,complexPhysicalPair,Complex.mul_re,Complex.mul_im] <;>
        linarith only [J0,J1]
    · have L := (gnc_actual_complex_cut_star_re_im p q s J i).2
      rw [L,JI]
      fin_cases i <;>
        simp [J,Z,complexPhysicalPair,Complex.mul_re,Complex.mul_im] <;>
        linarith only [J0',J1']
  · funext i
    apply Complex.ext
    · have L := (gnc_actual_complex_cut_star_re_im p q s Y i).1
      rw [L,YR]
      fin_cases i <;>
        simp [Y,Z,complexPhysicalPair,Complex.mul_re,Complex.mul_im] <;>
        linarith only [Y0,Y1]
    · have L := (gnc_actual_complex_cut_star_re_im p q s Y i).2
      rw [L,YI]
      fin_cases i <;>
        simp [Y,Z,complexPhysicalPair,Complex.mul_re,Complex.mul_im] <;>
        linarith only [Y0',Y1']
  · change complexPhysicalPair F H 0 1=Complex.I*((Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s:ℝ):ℂ)*
      complexPhysicalPair F H 2 3
    apply Complex.ext <;>
      simp [complexPhysicalPair,Complex.mul_re,Complex.mul_im] <;>
      linarith only [E,E']

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_complex_cut_star_re_im
#print axioms EMClassification.WedgeEdge.gnc_actual_same_field_complex_nonorthogonal_helicities
