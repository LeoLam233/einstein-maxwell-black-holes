import TOD4_HORIZONTAL_GAUSS_CONTORSION_R2
import TOD4_HORIZONTAL_POTGRAD_SAME_FIELD_R2

/-! The same positively oriented normal frame reads the spatial
Faraday and dual entries as −star_h B and star_h E. Evaluating the
actual pulled Re S=−m Ω on the three cyclic spatial pairs then
produces B+Q=mc for the original two transformed physical fields. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
open scoped BigOperators Matrix
noncomputable section

def sameNormalElectric (Z : FourMatrix) : V3 := fun i => -Z 0 i.succ

theorem actualNormalFrame_reads_spatial_Maxwell
    (g F J : FourMatrix) (s : ℝ)
    (hs : s=1 ∨ s = -1) (hg : g.det < 0)
    (hJ : 0 < s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (hF : ∀ i j, F i j = -F j i) :
    let F₀ := J.transpose*F*J
    let G₀ := J.transpose*physicalPointDual g F s*J
    let E := sameNormalElectric F₀
    let B := sameNormalElectric G₀
    ∀ i j : Ix3, F₀ i.succ j.succ = -horizontalCurvatureMatrix B i j ∧
      G₀ i.succ j.succ = horizontalCurvatureMatrix E i j := by
  let F₀ := J.transpose*F*J
  let G := physicalPointDual g F s
  let G₀ := J.transpose*G*J
  let E := sameNormalElectric F₀
  let B := sameNormalElectric G₀
  let b : V3 := ![F₀ 2 3,F₀ 3 1,F₀ 1 2]
  have hF' : F.transpose = -F := by
    ext i j
    exact hF j i
  have hSkT : F₀.transpose = -F₀ := by
    unfold F₀
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hF']
    noncomm_ring
  have hSk (i j : Ix4) : F₀ i j = -F₀ j i :=
    congrArg (fun A : FourMatrix => A j i) hSkT
  have hE : F₀ = orthoEM2 (-E) b := by
    rw [orthoEM2_general_skew F₀ hSk]
    congr 1
    funext i
    fin_cases i <;> simp [E,sameNormalElectric]
  have hEta : ηLorentzFour.det < 0 := by rw [ηLorentzFour_det]; norm_num
  have hH : G₀ = orthoEM2 b E := by
    have h := physicalPointDual_covariant g ηLorentzFour F F₀ J 1 s
      (Or.inl rfl) hs hg hEta hm rfl (by simpa only [one_mul] using hJ)
    change physicalPointDual ηLorentzFour F₀ 1 = G₀ at h
    rw [←h,hE,actualHodge_flat_electric_magnetic,one_smul]
    congr 1
    funext i
    simp
  have hb : b = -B := by
    funext i
    change b i = -(-(G₀ 0 i.succ))
    rw [neg_neg,hH]
    fin_cases i <;> simp [orthoEM2]
  dsimp only
  intro i j
  change F₀ i.succ j.succ = -horizontalCurvatureMatrix B i j ∧
    G₀ i.succ j.succ = horizontalCurvatureMatrix E i j
  rw [hE,hH,hb]
  fin_cases i <;> fin_cases j <;> simp [orthoEM2,horizontalCurvatureMatrix]

theorem actualHorizontal_curvature_field_from_same_pairs
    (g F F1 J : FourMatrix) (s m p j : ℝ) (c : V3)
    (hs : s=1 ∨ s = -1) (hg : g.det < 0)
    (hJ : 0 < s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (hF : ∀ i k, F i k = -F k i) (hF1 : ∀ i k, F1 i k = -F1 k i)
    (hSource : ∀ u v : Ix3,
      (J.transpose*F*J) u.succ v.succ + p*(J.transpose*F1*J) u.succ v.succ +
        j*(J.transpose*physicalPointDual g F1 s*J) u.succ v.succ =
      -m*horizontalCurvatureMatrix c u v) :
    let B := sameNormalElectric (J.transpose*physicalPointDual g F s*J)
    let E1 := sameNormalElectric (J.transpose*F1*J)
    let B1 := sameNormalElectric (J.transpose*physicalPointDual g F1 s*J)
    B+qRaw p j E1 B1 = m • c := by
  let B := sameNormalElectric (J.transpose*physicalPointDual g F s*J)
  let E1 := sameNormalElectric (J.transpose*F1*J)
  let B1 := sameNormalElectric (J.transpose*physicalPointDual g F1 s*J)
  have hF₀ := actualNormalFrame_reads_spatial_Maxwell g F J s hs hg hJ hm hF
  have hF₁ := actualNormalFrame_reads_spatial_Maxwell g F1 J s hs hg hJ hm hF1
  have H (u v : Ix3) :
      -horizontalCurvatureMatrix B u v - p*horizontalCurvatureMatrix B1 u v +
        j*horizontalCurvatureMatrix E1 u v = -m*horizontalCurvatureMatrix c u v := by
    have h := hSource u v
    rw [(hF₀ u v).1,(hF₁ u v).1,(hF₁ u v).2] at h
    change _ = _ at h
    linarith only [h]
  dsimp only
  change B+qRaw p j E1 B1=m • c
  funext i
  fin_cases i
  · have h := H 1 2
    simp [horizontalCurvatureMatrix] at h
    simp [qRaw,smul_eq_mul]
    linarith only [h]
  · have h := H 2 0
    simp [horizontalCurvatureMatrix] at h
    simp [qRaw,smul_eq_mul]
    linarith only [h]
  · have h := H 0 1
    simp [horizontalCurvatureMatrix] at h
    simp [qRaw,smul_eq_mul]
    linarith only [h]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNormalFrame_reads_spatial_Maxwell
#print axioms EMClassification.Tod4.actualHorizontal_curvature_field_from_same_pairs