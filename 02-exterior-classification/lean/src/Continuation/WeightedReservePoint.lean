import C30RLead14PhysicalAngleAtR6
import C30RLead14OriginalAngleJetsR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "D" => @normActualOrdinaryPartial SpaceTimeModel _ _

/-- The manuscript's 2/0/3 reserve stated in one original smooth
ambient chart. It contains no price for the graph or its curvature. -/
structure C30RLead14OriginalWeightedReserve
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (p : SpaceTimeModel) (a b C L : ℝ) : Prop where
  a0 : 0≤a
  b0 : 0≤b
  C0 : 0≤C
  L0 : 0<L
  hL : L≤graphActualClockSquare G σ p
  gVal : graphMatrixPrice (G p) a
  invVal : graphMatrixPrice (G p)⁻¹ b
  gFirst : ∀ i,graphMatrixPrice (graphMetricD G p (eAxis i)) a
  gSecond : ∀ i l,graphMatrixPrice (graphMetricDD G p (eAxis i) (eAxis l)) a
  clockVal : ∀ i,|graphActualClockCovector σ p i|≤C
  clockFirst : ∀ i r,|D (fun y=>graphActualClockCovector σ y i) (eAxis r) p|≤C
  clockSecond : ∀ i r k,|D (D (fun y=>graphActualClockCovector σ y i) (eAxis r)) (eAxis k) p|≤C

def c30rLead14OriginalWeightedConstant (a b C L : ℝ) : ℝ :=
  let A := 6*b*a
  let A₁ := 6*(16*b^2*a+b)*a
  let V := c30rLead14TrueObserverJetConstant a b C L
  c30rLead14AmbientAnglePrice b a A A₁ V V V (C+4*A*C)

theorem c30rLead14_original_observer_constant_nonnegative (a b C L : ℝ)
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤C) (lp : 0<L) :
    0≤c30rLead14TrueObserverJetConstant a b C L := by
  unfold c30rLead14TrueObserverJetConstant
  dsimp only
  positivity

theorem c30rLead14_original_graph_universal_weight_constant_nonnegative (a b C L : ℝ)
    (ap : 0≤a) (bp : 0≤b) (cp : 0≤C) (lp : 0<L) :
    0≤c30rLead14OriginalWeightedConstant a b C L := by
  have v := c30rLead14_original_observer_constant_nonnegative a b C L ap bp cp lp
  unfold c30rLead14OriginalWeightedConstant c30rLead14AmbientAnglePrice
  dsimp only
  positivity

/-- Read the actual two directional derivatives of the same scalar
clock while leaving the ambient connection correction explicit. -/
theorem c30rLead14_true_clock_axis_hessian_from_its_first_covector_jet
    (σ : SpaceTimeModel→ℝ) (p : SpaceTimeModel) (S : ContDiffAt ℝ 2 σ p)
    (i l : Ix4) :
    fderiv ℝ (fderiv ℝ σ) p (eAxis i) (eAxis l)=
      D (fun y=>graphActualClockCovector σ y l) (eAxis i) p := by
  change fderiv ℝ (fderiv ℝ σ) p (eAxis i) (eAxis l)=
    fderiv ℝ (fun y=>fderiv ℝ σ y (eAxis l)) p (eAxis i)
  have Sd := ((S.fderiv_right (m:=1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  rw [(Sd.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (eAxis l) p)).fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,_root_.zero_apply,map_zero,zero_add]
  rfl

set_option maxHeartbeats 0 in
/-- All weighted directional prices on the genuine maximal graph
follow from the original ambient jet reserve of the paper. The graph
itself has no second fundamental form, lapse or angle estimate in the
premises. The normal chart is the actual normalized immersion. -/
theorem c30rLead14_true_normal_weighted_jets_from_the_paper_original_reserve
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (j n : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (U : Set SpaceModel) (Uo : IsOpen U) (X : x∈U)
    (O : Set SpaceTimeModel) (Oo : IsOpen O) (pO : j x∈O)
    (Gg : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (Gi : ∀ y∈O,IsUnit (G y).det)
    (H0 : actualGraphImmersionNativeH G j x=1)
    (HD : ∀ a,graphMetricD (actualGraphImmersionNativeH G j) x a=0)
    (HS : ∀ i l,ContDiffOn ℝ ∞ (fun y=>actualGraphImmersionNativeH G j y i l) U)
    (HI : ∀ y∈U,IsUnit (actualGraphImmersionNativeH G j y).det)
    (jC : ContDiffOn ℝ ∞ j U) (nC : ContDiffOn ℝ ∞ n U)
    (sigmaC : ContDiffAt ℝ 3 σ (j x))
    (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (MN : ∀ y∈U,MetricJetAt G (j y) ∧ MetricConnectionAt G (j y) ∧
      (∀ v,(∀ w,chartB G (j y) w v=0)→v=0) ∧
      (∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)∧
      chartB G (j y) (n y) (n y)= -1 ∧ actualGraphImmersionMaximalGauge G j n y=0)
    (F : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Fread : ∀ a b,chartB G (j x) a b=graphMinkowskiPair (F a) (F b))
    (S : (G (j x)).transpose=G (j x))
    (future : 0< -chartB G (j x) (n x) (graphActualTemporalObserver G σ (j x)))
    (a b C L : ℝ) (P : C30RLead14OriginalWeightedReserve G σ (j x) a b C L) :
    let V := graphActualTemporalObserver G σ
    let f := actualWrittenGraphAngle G j n (V∘j)
    let v := f x
    let α := (graphActualClockSquare G σ (j x))^((1/2):ℝ)
    let E := c30rLead14OriginalWeightedConstant a b C L
    let η := fun y=>Real.log (f y)
    let z (i : Ix3) := endUnitAxis i
    (L^((1/2):ℝ))≤α ∧ 1≤v ∧ (∑ i : Ix3,(fderiv ℝ (σ∘j) x (z i))^2)=α^2*(v^2-1) ∧
      -(E*v^2)≤(∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (σ∘j) y (z i)) x (z i)) ∧
      (1/4)*(∑ i : Ix3,(fderiv ℝ η x (z i))^2)-E*v^2≤
        ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ η y (z i)) x (z i) := by
  intro V f v α E η z
  let p := j x
  let A := 6*b*a
  let A₁ := 6*(16*b^2*a+b)*a
  let B := c30rLead14TrueObserverJetConstant a b C L
  have AP : 0≤A := by have := P.a0; have := P.b0; dsimp only [A]; positivity
  have A₁P : 0≤A₁ := by have := P.a0; have := P.b0; dsimp only [A₁]; positivity
  have BP : 0≤B := c30rLead14_original_observer_constant_nonnegative a b C L P.a0 P.b0 P.C0 P.L0
  have C₁ : 0≤C+4*A*C := by have := P.C0; positivity
  have SS : ContDiffAt ℝ 2 σ p := sigmaC.of_le (by norm_num)
  have Ssn : ∀ᶠ y in 𝓝 p,DifferentiableAt ℝ σ y :=
    (SS.eventually (by decide)).mono (fun y Y=>Y.differentiableAt (by decide))
  obtain ⟨V₂,h₀,h₁,h₂⟩ := c30rLead14_actual_temporal_observer_from_original_axis_reserve G σ O Oo p pO
    Gg Gi sigmaC a b C L P.a0 P.b0 P.C0 P.L0 P.hL P.invVal P.gFirst P.gSecond
    P.clockVal P.clockFirst P.clockSecond
  have Nv : ∀ᶠ y in 𝓝 p,DifferentiableAt ℝ V y :=
    (V₂.eventually (by decide)).mono (fun y Y=>Y.differentiableAt (by decide))
  obtain ⟨G₀,G₁⟩ := c30rLead14_original_metric_second_jet_pays_actual_Christoffel_prices G O Oo p pO
    Gg Gi a b P.a0 P.b0 P.invVal P.gFirst P.gSecond
  have σH (i l : Ix4) : |fderiv ℝ (fderiv ℝ σ) p (eAxis i) (eAxis l)|≤C := by
    rw [c30rLead14_true_clock_axis_hessian_from_its_first_covector_jet σ p SS i l]
    exact P.clockFirst l i
  have hh := c30rLead14_original_clock_and_metric_jets_pay_the_actual_clock_hessian_axes
    G σ p A C AP P.C0 G₀ P.clockVal σH
  refine ⟨Real.rpow_le_rpow P.L0.le P.hL (by norm_num),?_⟩
  exact c30rLead14_actual_normal_maximal_graph_pays_every_weighted_jet G σ j n x U Uo X H0 HD HS HI jC nC
    SS near MN Ssn F Fread (Gi p pO) S (P.L0.trans_le P.hL) future V₂ Nv b a A A₁ B B B (C+4*A*C)
    P.b0 P.a0 AP A₁P BP BP BP C₁ (fun i=>P.invVal i i) P.gVal G₀ G₁ hh h₀ h₁ h₂

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_normal_weighted_jets_from_the_paper_original_reserve
