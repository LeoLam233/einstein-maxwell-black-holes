import TOD4_HORIZONTAL_ACTUAL_GAUSS_ENERGY_IN_SAME_FRAME_R3

/-! The C30R horizontal Gauss identity on a single actual
h-normal section chart, before imposing maximality. It consumes
the original differentiated frame, corrected stationary derivative
and the same physical Einstein pair; no curvature scalar is a
separate field or adjustable model. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

def actualHorizontalGaussFullFrame
    (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) : Ix4→SpaceTimeModel :=
  Fin.cases (n x) (fun i=>e i x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem actualHorizontal_Gauss_authenticated_same_chart
    (G F F₁ : Cov2) (h : SpatialCov2) (σ : SpaceTimeModel→L[ℝ]SpaceModel)
    (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n Y : SpaceTimeModel→SpaceTimeModel)
    (P : Ix3→Ix3→Ix3→SpaceTimeModel→ℝ) (A : Ix3→Ix3→SpaceTimeModel→ℝ)
    (X c : SpaceModel→V3) (K : M3) (N b Epot p j : ℝ) (x : SpaceTimeModel)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (hR : ∀ i,ContDiffAt ℝ (1+1) (e i) x)
    (hΩ : ∀ i j,chartTrueFieldBracket (e i) (e j) x=horizontalCurvatureMatrix (c (σ x)) i j • Y x)
    (hSplit : ∀ i j,(fun y=>normChartNabla G (e j) y (e i y)) =ᶠ[𝓝 x]
      (fun y=>(∑ b : Ix3,P i j b y • e b y)+A i j y • n y))
    (orth : ∀ a b,chartB G x (actualHorizontalGaussFullFrame e n x a)
      (actualHorizontalGaussFullFrame e n x b)=normDFrame a b)
    (hPS : ∀ i j k,DifferentiableAt ℝ (P i j k) x)
    (hAS : ∀ i j,DifferentiableAt ℝ (A i j) x) (hn : DifferentiableAt ℝ n x)
    (hNor : ∀ i l,chartB G x (normChartNabla G n x (e i x)) (e l x)=A i l x)
    (hSym : ∀ i j,K i j=K j i)
    (hA : ∀ i j,A i j x=K i j+(N/2)*horizontalCurvatureMatrix (c (σ x)) i j)
    (normal : h (σ x)=1)
    (hN : ∀ u v,normCutIntrinsicGamma h (σ x) u v=0)
    (hV : ∀ i,σ (e i x)=endUnitAxis i)
    (hG : ∀ i j,DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis j)) (σ x))
    (hC : ∀ i j k,DifferentiableAt ℝ (fun z=>horizontalContorsionSlot (X z) (c z) i j k) (σ x))
    (hP : ∀ i j k,P i j k=ᶠ[𝓝 x] fun z=>actualHorizontalSpatialGammaSlots h i j k (σ z)+
      horizontalContorsionSlot (X (σ z)) (c (σ z)) i j k)
    (s : ℝ) (hs : s=1 ∨ s= -1) (hg : (G x).det<0)
    (hJ : 0<s*(normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose.det)
    (eq : ∀ i k,ricci G x i k=2*emStress G F x i k+2*emStress G F₁ x i k)
    (alt : ∀ i k,F x i k= -F x k i) (alt₁ : ∀ i k,F₁ x i k= -F₁ x k i) :
    let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    let eR (H : Cov2) := sameNormalElectric (J.transpose*H x*J)
    let bR (H : Cov2) := sameNormalElectric (J.transpose*physicalPointDual (G x) (H x) s*J)
    let V := b • eR F-Epot • bR F-qRaw p j (eR F₁) (bR F₁)
    (∀ i j,chartB G x (normChartNabla G (e j) x (Y x)) (e i x)= -horizontalCurvatureMatrix V i j) →
    actualHorizontalIntrinsicScalar h (σ x)/2=
      sq3 (eR F)+sq3 (bR F)+(sq3 (eR F₁)+sq3 (bR F₁))+
        (matrixSq K-(∑ i : Ix3,K i i)^2)/2-
        actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) (σ x)-
        (N^2*sq3 (c (σ x))+(dot3 (X (σ x)) (c (σ x)))^2)/4+
        dot3 (c (σ x)) (Epot • bR F+qRaw p j (eR F₁) (bR F₁)-b • eR F) := by
  intro J eR bR V hY
  have orthE (a b : Ix3) : chartB G x (e a x) (e b x)=(if a=b then (1:ℝ) else 0) := by
    have H := orth a.succ b.succ
    simpa only [actualHorizontalGaussFullFrame,Fin.cases_succ,normDFrame,Matrix.diagonal_apply,
      normFrameSign,Fin.succ_ne_zero,Fin.succ_inj,ite_false] using H
  have orthN (a : Ix3) : chartB G x (n x) (e a x)=0 := by
    have H := orth 0 a.succ
    simpa only [actualHorizontalGaussFullFrame,Fin.cases_zero,Fin.cases_succ,normDFrame,
      Matrix.diagonal_apply,(Ne.symm (Fin.succ_ne_zero a)),ite_false] using H
  have hTrue := actualHorizontal_Gauss_true_contracted G e n Y P A x M hR
    (horizontalCurvatureMatrix (c (σ x))) hΩ hSplit orthE orthN hPS hAS hn hNor
  have hDE := actualHorizontal_Gauss_derivative_trace_same_chart h X c σ P e x normal hN hV hG hC hP
  have hPP (i j k : Ix3) : P i j k x=horizontalContorsionSlot (X (σ x)) (c (σ x)) i j k := by
    rw [(hP i j k).eq_of_nhds]
    unfold actualHorizontalSpatialGammaSlots
    rw [hN]
    simp
  have frameRead (i : Ix3) : actualHorizontalGaussFullFrame e n x i.succ=e i x := rfl
  have energy := actualHorizontal_ambient_scalar_is_same_Maxwell_energy M near
    (actualHorizontalGaussFullFrame e n x) orth s hs hg hJ eq alt alt₁
  dsimp only at energy
  simp only [frameRead] at energy
  have hEnergy : actualHorizontalScalarAmbient G e x=
      2*(sq3 (eR F)+sq3 (bR F)+(sq3 (eR F₁)+sq3 (bR F₁))) := by
    exact energy
  have C := actualHorizontal_Gauss_sources_same_frames G e Y P A x K (eR F) (bR F)
    (X (σ x)) (c (σ x)) V N (sq3 (eR F₁)+sq3 (bR F₁)) (actualHorizontalIntrinsicScalar h (σ x))
    (actualHorizontalIntrinsicDivergence h (fun z=>cross3 (X z) (c z)) (σ x))
    hSym hPP hA hDE hY hEnergy hTrue
  let U := Epot • bR F+qRaw p j (eR F₁) (bR F₁)-b • eR F
  have neg : V= -U := by
    funext i
    change b*eR F i-Epot*bR F i-qRaw p j (eR F₁) (bR F₁) i=
      -(Epot*bR F i+qRaw p j (eR F₁) (bR F₁) i-b*eR F i)
    ring
  have sign : dot3 (c (σ x)) V= -dot3 (c (σ x)) U := by
    rw [neg]
    unfold dot3
    simp only [Pi.neg_apply]
    ring
  rw [sign] at C
  simpa only [sub_neg_eq_add,U] using C

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontal_Gauss_authenticated_same_chart