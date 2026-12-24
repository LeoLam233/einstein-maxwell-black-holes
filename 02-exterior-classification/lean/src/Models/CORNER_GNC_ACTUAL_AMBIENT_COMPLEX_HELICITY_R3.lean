import TOD2_CORNER_GNC_ACTUAL_COMPLEX_NULL_SCREEN_HELICITY_R5

/-! Read the same two physical helicities before changing the
Gaussian-null basis. The two screen shifted components are the
actual C30R Y=X+GJ/2−r ι_{h♯}B (not a new field). -/
namespace EMClassification.WedgeEdge
open Tod4
open scoped BigOperators
noncomputable section
set_option autoImplicit false



def gncAmbientComplexJ (Z:GIx→GIx→ℂ) : Fin 2→ℂ := ![Z 1 2,Z 1 3]
def gncAmbientComplexY (b2 b3 G:ℝ) (Z:GIx→GIx→ℂ) : Fin 2→ℂ :=
  ![Z 0 2+(G/2:ℝ)*Z 1 2+b2*Z 2 2+b3*Z 3 2,
    Z 0 3+(G/2:ℝ)*Z 1 3+b2*Z 2 3+b3*Z 3 3]
def gncAmbientComplexE (b2 b3:ℝ) (Z:GIx→GIx→ℂ) : ℂ :=
  Z 0 1+b2*Z 2 1+b3*Z 3 1

set_option maxHeartbeats 900000 in
theorem gnc_actual_ambient_same_Maxwell_cut_helicities
    (a b c p q s:ℝ) (P:0<p) (D:0<gncScreenDet p q s) (F:GMat)
    (A:∀i j:GIx,F j i= -F i j) :
    let g := gncMetricMat a b c p q s
    let Z := complexPhysicalPair F (physicalPointDual g F 1)
    let d := gncScreenDet p q s
    let b2 := (q*c-s*b)/d
    let b3 := (q*b-p*c)/d
    let G := -a-b*b2-c*b3
    let J := gncAmbientComplexJ Z
    let Y := gncAmbientComplexY b2 b3 G Z
    gncNullCutComplexStar p q s J=Complex.I • J ∧
      gncNullCutComplexStar p q s Y=(-Complex.I) • Y ∧
      gncAmbientComplexE b2 b3 Z=Complex.I*((Real.sqrt d/d:ℝ):ℂ)*Z 2 3 := by
  let g := gncMetricMat a b c p q s
  let H := physicalPointDual g F 1
  let Z := complexPhysicalPair F H
  let d := gncScreenDet p q s
  let b2 := (q*c-s*b)/d
  let b3 := (q*b-p*c)/d
  let G := -a-b*b2-c*b3
  let L := gncWrittenNullScreenShift a b c p q s
  let E := L.transpose*F*L
  let K := L.transpose*H*L
  have ha (i j:GIx) : H j i= -H i j := by
    let G₀ : SpaceTimeModel→GMat := fun _=>g
    let F₀ : SpaceTimeModel→GMat := fun _=>F
    have H0 : writtenFixedHodge G₀ F₀ 1 0=H := writtenFixedHodge_eq_physical G₀ F₀ 1 0
    have U := writtenFixedHodge_skew G₀ F₀ 1 0 j i
    rwa [H0] at U
  have ez : F 1 1=0 := by linarith only [A 1 1]
  have hz : H 1 1=0 := by linarith only [ha 1 1]
  have ea (i j:GIx) : E j i= -E i j := by
    have h := gnc_written_null_Hodge_upper_is_skew L.transpose F A i j
    rwa [Matrix.transpose_transpose] at h
  have dual : physicalPointDual (gncMetricMat 0 0 0 p q s) E 1=K :=
    gnc_actual_written_null_screen_shift_preserves_physical_dual a b c p q s D F
  have ands := gnc_actual_same_field_complex_nonorthogonal_helicities p q s P D E ea
  dsimp only at ands
  rw [dual] at ands
  let W := complexPhysicalPair E K
  have WJ : (![W 1 2,W 1 3]:Fin 2→ℂ)=gncAmbientComplexJ Z := by
    funext i
    fin_cases i <;>
      simp [W,E,K,L,Z,complexPhysicalPair,gncWrittenNullScreenShift,gncAmbientComplexJ,Matrix.mul_apply,
        Matrix.transpose_apply,Fin.sum_univ_four]
  have WY : (![W 0 2,W 0 3]:Fin 2→ℂ)=gncAmbientComplexY b2 b3 G Z := by
    funext i
    fin_cases i <;>
      simp [W,E,K,L,Z,gncWrittenNullScreenShift,gncAmbientComplexY,complexPhysicalPair,Matrix.mul_apply,
        Matrix.transpose_apply,Fin.sum_univ_four,b2,b3,G,d] <;>
      ring
  have WE : W 0 1=gncAmbientComplexE b2 b3 Z := by
    simp [W,E,K,L,Z,gncWrittenNullScreenShift,gncAmbientComplexE,complexPhysicalPair,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_four,ez,hz,b2,b3,d]
    ring
  have WB : W 2 3=Z 2 3 := by
    simp [W,E,K,L,Z,gncWrittenNullScreenShift,complexPhysicalPair,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_four]
  change gncNullCutComplexStar p q s ![W 1 2,W 1 3]=Complex.I • ![W 1 2,W 1 3] ∧
      gncNullCutComplexStar p q s ![W 0 2,W 0 3]=(-Complex.I) • ![W 0 2,W 0 3] ∧
      W 0 1=Complex.I*((Real.sqrt d/d:ℝ):ℂ)*W 2 3 at ands
  rwa [WJ,WY,WE,WB] at ands

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_ambient_same_Maxwell_cut_helicities
