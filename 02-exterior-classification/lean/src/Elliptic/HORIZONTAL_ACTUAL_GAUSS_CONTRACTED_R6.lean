import TOD4_HORIZONTAL_ACTUAL_GAUSS_DIFFERENTIATED_SPLIT_R6

/-! Contract the true Gauss tensor in the same moving field and
retain the vertical bracket. The three derivative/square/bracket
sums below are the ones in C30R, not a separate metric model. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualHorizontalScalarAmbient
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,chartB G x (normChartCurvature G x (e i x) (e j x) (e j x)) (e i x)

def actualHorizontalConnectionTraceDer
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (e : Ix3→SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,(fderiv ℝ (P j j i) x (e i x)-fderiv ℝ (P i j i) x (e j x))

def actualHorizontalConnectionTraceSquare
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,∑ b : Ix3,(P j j b x*P i b i x-P i j b x*P j b i x)

def actualHorizontalNormalTraceSquare
    (A : Ix3→Ix3→SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℝ :=
  (∑ i : Ix3,A i i x)^2-(∑ i : Ix3,∑ j : Ix3,A i j x*A j i x)

def actualHorizontalVerticalCurvatureTrace
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (Y : SpaceTimeModel→SpaceTimeModel)
    (Ω : M3) (x : SpaceTimeModel) : ℝ :=
  -(∑ i : Ix3,∑ j : Ix3,Ω i j*chartB G x (normChartNabla G (e j) x (Y x)) (e i x))

theorem actualHorizontal_Gauss_true_contracted
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n Y : SpaceTimeModel→SpaceTimeModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (A : Ix3→Ix3→SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (M : MetricConnectionAt G x)
    (hR : ∀ i,ContDiffAt ℝ (1+1) (e i) x)
    (Ω : M3) (hΩ : ∀ i j,chartTrueFieldBracket (e i) (e j) x=Ω i j • Y x)
    (hSplit : ∀ i j,(fun y=>normChartNabla G (e j) y (e i y)) =ᶠ[𝓝 x]
      (fun y=>(∑ b : Ix3,P i j b y • e b y)+A i j y • n y))
    (orth : ∀ a b,chartB G x (e a x) (e b x)=(if a=b then 1 else 0))
    (hnl : ∀ l,chartB G x (n x) (e l x)=0)
    (hP : ∀ i j k,DifferentiableAt ℝ (P i j k) x)
    (hA : ∀ i j,DifferentiableAt ℝ (A i j) x) (hn : DifferentiableAt ℝ n x)
    (hNor : ∀ i l,chartB G x (normChartNabla G n x (e i x)) (e l x)=A i l x) :
    actualHorizontalScalarAmbient G e x =
      actualHorizontalConnectionTraceDer P e x+actualHorizontalConnectionTraceSquare P x+
        actualHorizontalNormalTraceSquare A x+actualHorizontalVerticalCurvatureTrace G e Y Ω x := by
  have H (i j : Ix3) := actualHorizontal_Gauss_true_four_slots G e n Y P A x M hR Ω hΩ hSplit
    orth hnl hP hA hn hNor i j j i
  unfold actualHorizontalScalarAmbient actualHorizontalConnectionTraceDer actualHorizontalConnectionTraceSquare
    actualHorizontalNormalTraceSquare actualHorizontalVerticalCurvatureTrace
  have hA1 : (∑ i : Ix3, ∑ j : Ix3,A j j x*A i i x) = (∑ i : Ix3,A i i x)^2 := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  rw [Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>Finset.sum_congr rfl (fun j _=>H i j))]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hA1]
  ring

theorem actualHorizontal_Gauss_sources_same_frames
    (G : Cov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel) (Y : SpaceTimeModel→SpaceTimeModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (A : Ix3→Ix3→SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (K : M3) (E B X c U : V3) (N S Rh divZ : ℝ)
    (hSym : ∀ i j,K i j=K j i)
    (hP : ∀ i j k,P i j k x=horizontalContorsionSlot X c i j k)
    (hA : ∀ i j,A i j x=K i j+(N/2)*horizontalCurvatureMatrix c i j)
    (hDer : actualHorizontalConnectionTraceDer P e x=Rh+2*divZ)
    (hY : ∀ i j,chartB G x (normChartNabla G (e j) x (Y x)) (e i x)= -horizontalCurvatureMatrix U i j)
    (hG : actualHorizontalScalarAmbient G e x=2*(sq3 E+sq3 B+S))
    (hTrue : actualHorizontalScalarAmbient G e x=
      actualHorizontalConnectionTraceDer P e x+actualHorizontalConnectionTraceSquare P x+
        actualHorizontalNormalTraceSquare A x+
          actualHorizontalVerticalCurvatureTrace G e Y (horizontalCurvatureMatrix c) x) :
    Rh/2 = sq3 E+sq3 B+S+(matrixSq K-(∑ i : Ix3,K i i)^2)/2-divZ-
      (N^2*sq3 c+(dot3 X c)^2)/4-dot3 c U := by
  have hP₂ : actualHorizontalConnectionTraceSquare P x=(dot3 X c)^2/2 := by
    unfold actualHorizontalConnectionTraceSquare
    simp_rw [hP]
    exact actualHorizontalContorsion_doubleProduct X c
  have hA₂ : actualHorizontalNormalTraceSquare A x=
      (∑ i : Ix3,K i i)^2-(matrixSq K-N^2*sq3 c/2) := by
    have z (i : Ix3) : horizontalCurvatureMatrix c i i=0 := by fin_cases i <;> rfl
    unfold actualHorizontalNormalTraceSquare
    simp_rw [hA]
    simp only [z,mul_zero,add_zero]
    rw [actualHorizontalNormalSquare K N c hSym]
  have hY₂ : actualHorizontalVerticalCurvatureTrace G e Y (horizontalCurvatureMatrix c) x=
      2*dot3 c U := by
    unfold actualHorizontalVerticalCurvatureTrace
    simp_rw [hY]
    exact actualHorizontalGauss_bracketRead c U
  rw [hDer,hP₂,hA₂,hY₂] at hTrue
  exact actualHorizontalGauss_scalar_receipt Rh (∑ i : Ix3,K i i) N S divZ
    (actualHorizontalScalarAmbient G e x) K X c E B U hG (by linarith only [hTrue])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_Gauss_true_contracted
#print axioms EMClassification.Tod4.actualHorizontal_Gauss_sources_same_frames