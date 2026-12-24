import TOD4_HORIZONTAL_ACTUAL_TWO_FIELD_SCALAR_TRACE_R3
import TOD4_HORIZONTAL_ACTUAL_GAUSS_DERIVATIVE_TRACE_R3

/-! Actual Lorentz normal electric and magnetic energies in the
original horizontal scalar Gauss calculation. The frame rows feed
Einstein, and their transpose feeds the same oriented Hodge pull. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

theorem actualHorizontal_eta_same_frame_metric :
    ηLorentzFour=normDFrame := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ηLorentzFour,Tod3.Recovery.mpChartDiagonal,normDFrame,normFrameSign]

theorem actualHorizontal_normal_field_square_in_same_frame
    (g F J : FourMatrix) (s : ℝ) (hs : s=1 ∨ s= -1) (hg : g.det<0)
    (hJ : 0<s*J.det) (hm : ηLorentzFour=J.transpose*g*J)
    (hF : ∀ i j,F i j= -F j i) :
    let L := J.transpose*F*J
    let E := sameNormalElectric L
    let B := sameNormalElectric (J.transpose*physicalPointDual g F s*J)
    (∑ i : Ix4,∑ j : Ix4,(L i j)^2)=2*(sq3 E+sq3 B) := by
  intro L E B
  have hL' : L.transpose= -L := by
    change (J.transpose*F*J).transpose= -(J.transpose*F*J)
    have k : F.transpose= -F := by ext i j; exact hF j i
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,k]
    noncomm_ring
  have hL (i j : Ix4) : L i j= -L j i :=
    congrArg (fun M : FourMatrix=>M j i) hL'
  have hB (i j : Ix3) : L i.succ j.succ= -horizontalCurvatureMatrix B i j :=
    (actualNormalFrame_reads_spatial_Maxwell g F J s hs hg hJ hm hF i j).1
  have R := orthoEM2_general_skew L hL
  have a : (![L 0 1,L 0 2,L 0 3] : V3) = -E := by
    funext i
    fin_cases i <;> simp [E,sameNormalElectric]
  have b : (![L 2 3,L 3 1,L 1 2] : V3)= -B := by
    funext i
    fin_cases i
    · simpa [horizontalCurvatureMatrix] using hB 1 2
    · simpa [horizontalCurvatureMatrix] using hB 2 0
    · simpa [horizontalCurvatureMatrix] using hB 0 1
  rw [a,b] at R
  rw [R]
  simp [orthoEM2,sq3,dot3,Fin.sum_univ_succ]
  ring

theorem actualHorizontal_ambient_scalar_is_same_Maxwell_energy
    {G F₀ F₁ : Cov2} {x : SpaceTimeModel}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel) (ortho : ∀ i j,chartB G x (e i) (e j)=normDFrame i j)
    (s : ℝ) (hs : s=1 ∨ s= -1) (hg : (G x).det<0)
    (hJ : 0<s*(normFrameRows e).transpose.det)
    (eq : ∀ i j,ricci G x i j=2*emStress G F₀ x i j+2*emStress G F₁ x i j)
    (alt₀ : ∀ i j,F₀ x i j= -F₀ x j i) (alt₁ : ∀ i j,F₁ x i j= -F₁ x j i) :
    let J := (normFrameRows e).transpose
    let E (F : Cov2) := sameNormalElectric (J.transpose*F x*J)
    let B (F : Cov2) := sameNormalElectric (J.transpose*physicalPointDual (G x) (F x) s*J)
    (∑ i : Ix3,∑ j : Ix3,chartB G x (normChartCurvature G x (e i.succ) (e j.succ)
      (e j.succ)) (e i.succ))=2*(sq3 (E F₀)+sq3 (B F₀)+(sq3 (E F₁)+sq3 (B F₁))) := by
  intro J E B
  have h := norm_frame_gram_from_actual_ortho G x e ortho
  have hM : ηLorentzFour=J.transpose*(G x)*J := by
    rw [actualHorizontal_eta_same_frame_metric]
    simpa only [J,Matrix.transpose_transpose,normFramePullMat] using h.symm
  have S := actualHorizontal_two_field_Einstein_normal_trace e ortho eq alt₀ alt₁
  have Q := actualHorizontal_spatial_curvature_two_Ricci M near e ortho S.1
  rw [Q]
  have T := S.2
  change _=(∑ i : Ix4,∑ j : Ix4,(normFramePullMat (normFrameRows e) (F₀ x) i j)^2)+
    (∑ i : Ix4,∑ j : Ix4,(normFramePullMat (normFrameRows e) (F₁ x) i j)^2) at T
  rw [T]
  have r (F : Cov2) (hAlt : ∀ i j,F x i j= -F x j i) :
      (∑ i : Ix4,∑ j : Ix4,(normFramePullMat (normFrameRows e) (F x) i j)^2)=2*(sq3 (E F)+sq3 (B F)) := by
    simpa only [E,B,J,Matrix.transpose_transpose,normFramePullMat] using
      actualHorizontal_normal_field_square_in_same_frame (G x) (F x) J s hs hg hJ hM hAlt
  rw [r F₀ alt₀,r F₁ alt₁]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_eta_same_frame_metric
#print axioms EMClassification.Tod4.actualHorizontal_normal_field_square_in_same_frame
#print axioms EMClassification.Tod4.actualHorizontal_ambient_scalar_is_same_Maxwell_energy