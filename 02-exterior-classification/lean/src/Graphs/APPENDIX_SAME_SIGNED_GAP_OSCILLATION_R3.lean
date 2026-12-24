import TOD4_GRAPH_APPENDIX_QUANTITATIVE_WEAK_PHASE_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_OSCILLATION_PHASE_R2

/-! Use the quantitative same weak phase lemma twice, with the
two signed gaps of one and the same bounded quotient. Coefficient
budgets and the inner scale are selected before the quotient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

abbrev ActualGraphOscMeasure (h : ℝ) : Measure SpaceModel :=
  (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) (2*h))

structure ActualGraphPositiveGapData (v : SpaceModel→ℝ) (h c₀ M J₀ J₁ D₀ : ℝ) where
  A : SpaceModel→Ix3→Ix3→ℝ
  b : SpaceModel→Ix3→ℝ
  c : SpaceModel→Ix3→ℝ
  d : SpaceModel→ℝ
  C : NNReal
  V : ℝ
  lip : LipschitzWith C v
  range : ∀ x,v x∈Icc 0 V
  measureA : ∀ i j,AEStronglyMeasurable (fun x=>A x i j) (ActualGraphOscMeasure h)
  measureb : ∀ i,AEStronglyMeasurable (fun x=>b x i) (ActualGraphOscMeasure h)
  measurec : ∀ i,AEStronglyMeasurable (fun x=>c x i) (ActualGraphOscMeasure h)
  measured : AEStronglyMeasurable d (ActualGraphOscMeasure h)
  boundA : ∀ᵐ x ∂ActualGraphOscMeasure h,∀ i j,|A x i j|≤M
  boundb : ∀ᵐ x ∂ActualGraphOscMeasure h,∀ i,|b x i|≤J₀
  boundc : ∀ᵐ x ∂ActualGraphOscMeasure h,∀ i,|c x i|≤J₁
  boundd : ∀ᵐ x ∂ActualGraphOscMeasure h,|d x|≤D₀
  elliptic : ∀ᵐ x ∂ActualGraphOscMeasure h,∀ a : SpaceModel,c₀*‖a‖^2≤
    ∑ i : Ix3,(∑ j : Ix3,A x i j*a j)*a i
  weak : ∀ (f : SpaceModel→ℝ) (L : NNReal),LipschitzWith L f → (∀ x,0≤f x) →
    tsupport f⊆closedBall (0:SpaceModel) (2*h) →
    0≤∫ x, (∑ i : Ix3,((∑ j : Ix3,A x i j*fderiv ℝ v x (horizonWrittenBasis j))+b x i*v x)*
        fderiv ℝ f x (horizonWrittenBasis i))+
      ((∑ i : Ix3,c x i*fderiv ℝ v x (horizonWrittenBasis i))+d x*v x)*f x

theorem actualGraph_same_signed_gap_oscillation
    {h c₀ M J₀ J₁ D₀ : ℝ} (hh : 0<h) (hh₁ : h≤1)
    (hc : 0<c₀) (hM : 0≤M) (hJ₀ : 0≤J₀) (hJ₁ : 0≤J₁) (hD : 0≤D₀) :
    ∃ η>0,η≤1 ∧ ∀ (w : SpaceModel→ℝ) (l S r : ℝ),
    l≤S → 0<r → (∀ y,w y∈Icc l S) →
    ActualGraphPositiveGapData (fun y=>w y-l+r) h c₀ M J₀ J₁ D₀ →
    ActualGraphPositiveGapData (fun y=>S-w y+r) h c₀ M J₀ J₁ D₀ →
    ∃ L U : ℝ,l≤L ∧ U≤S ∧ L≤U ∧
      U-L≤(1-η/2)*(S-l)+r ∧ ∀ y∈ball (0:SpaceModel) (h/4),w y∈Icc L U := by
  obtain ⟨η,hη,hη₁,H⟩ := actualGraph_uniform_weak_positive_phase hh hh₁
    (by norm_num : (0:ℝ)<1/2) hc hM hJ₀ hJ₁ hD
  refine ⟨η,hη,hη₁,?_⟩
  intro w l S r hl hr hwB DP DN
  have hw : Continuous w := by
    have E : w=(fun x=>(w x-l+r)+l-r) := by funext x; ring
    rw [E]
    exact (DP.lip.continuous.add continuous_const).sub continuous_const
  let m := (S-l)/2+r
  let μ := (volume : Measure SpaceModel).restrict (horizonCenteredPhysicalCube h)
  have hμ : μ univ<⊤ := by
    change ((volume : Measure SpaceModel).restrict (horizonCenteredPhysicalCube h)) univ<⊤
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono (horizon_centered_physical_cube_ball_bounds hh).2).trans_lt
      (isCompact_closedBall (0:SpaceModel) h).measure_lt_top
  let _ : IsFiniteMeasure μ := ⟨hμ⟩
  have hm : 0<m := by dsimp only [m]; linarith only [hl,hr]
  have read (v : SpaceModel→ℝ) (D : ActualGraphPositiveGapData v h c₀ M J₀ J₁ D₀)
      (P : Set SpaceModel) (hVol : (1/2)*(μ univ).toReal≤(μ P).toReal)
      (hPhase : ∀ᵐ x ∂(μ.restrict P),m≤v x) :
      ∀ x∈ball (0:SpaceModel) (h/4),η*m≤v x :=
    H D.A D.b D.c D.d v D.C D.V D.lip D.range D.measureA D.measureb D.measurec D.measured
      D.boundA D.boundb D.boundc D.boundd D.elliptic D.weak m hm P hVol hPhase
  apply actualGraph_oscillation_from_two_signed_positive_phases μ w (ball (0:SpaceModel) (h/4))
    hη.le hη₁ hr.le hl (fun y _=>hwB y)
  · intro HP
    let P : Set SpaceModel := {y|(l+S)/2≤w y}
    have mP : MeasurableSet P := isClosed_le continuous_const hw |>.measurableSet
    refine read _ DP P HP ((ae_restrict_mem mP).mono (fun y hy=>?_))
    change (l+S)/2≤w y at hy
    dsimp [m]
    linarith only [hy]
  · intro HN
    let P : Set SpaceModel := {y|w y≤(l+S)/2}
    have mP : MeasurableSet P := isClosed_le hw continuous_const |>.measurableSet
    refine read _ DN P HN ((ae_restrict_mem mP).mono (fun y hy=>?_))
    change w y≤(l+S)/2 at hy
    dsimp [m]
    linarith only [hy]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_signed_gap_oscillation