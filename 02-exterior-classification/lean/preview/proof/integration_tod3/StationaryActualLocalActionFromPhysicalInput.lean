import integration_tod3.StationaryActualOriginalChartProduction

/-! The C30R local Einstein–Maxwell action applied to the original
spacetime, with the normalized primitive produced by the true
closed two-form. The two global real Maxwell potentials and the
global twist are shared by all the local charts. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

theorem ActualAffinePhysicalBox.originalMaxwell_stationary (W : ActualAffinePhysicalBox H p)
    (i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>W.originalMaxwell y i j) W.dom := by
  have F := W.stationary_original_tensor H.F H.field_stationary
  have g := W.stationary_original_tensor H.g H.metric_stationary
  have D := actual_hodge_written_stationary W.metric (W.pullOriginal H.F) W.dom g F
  intro t x hx ht
  exact congrArg₂ Complex.mk (F i j t x hx ht) (D i j t x hx ht)

theorem ActualAffinePhysicalBox.originalPhi_stationary (W : ActualAffinePhysicalBox H p)
    (a b : M→ℝ)
    (sa : ∀ x∈H.outside,∀ t,a (H.flow.eval t x)=a x)
    (sb : ∀ x∈H.outside,∀ t,b (H.flow.eval t x)=b x) :
    translationInvariantOn (eAxis 0) (W.originalPhi a b) W.dom := by
  intro t x hx ht
  exact congrArg₂ Complex.mk (W.scalar_stationary a sa t x hx ht) (W.scalar_stationary b sb t x hx ht)

structure ActualBoxActionFamily (W : ActualAffinePhysicalBox H p) (a b ψ : M→ℝ) where
  primitive : CanonicalRotationPrimitive W.dom (originalU (W.originalErnst a b ψ)) (W.originalCorrected a b)
  transformed : ∀ (s : ℝ),0≤s → s≤1 →
    let t := Real.arccos s
    let U := originalU (W.originalErnst a b ψ)
    let w := fun y=>primitive.parameter y s
    let g' := registeredAngleMetric W.metric U (fun _=>w) t
    let P₁ := registeredAngleFirst U (W.originalPhi a b) W.originalMaxwell (W.originalCorrected a b) (fun _=>w) t
    let P₂ := registeredAngleSecond U (W.originalCorrected a b) (fun _=>w) t
    Real.cos t=s ∧ Real.sin t=Real.sqrt (1-s^2) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>g' y i j) W.dom) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₁ y i j) W.dom) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>P₂ y i j) W.dom) ∧
    ∀ x∈W.dom,registeredChiParameter U x s≠0 →
      (∃ J : R4,IsUnit J.det ∧ g' x=J.transpose*ηLorentzFour*J) ∧
      ActualRotationAt W.metric (W.originalErnst a b ψ) (W.originalPhi a b) W.originalMaxwell
        (W.originalCorrected a b) (fun _=>w) t x

theorem ActualAffinePhysicalBox.localCanonicalPhysicalAction (W : ActualAffinePhysicalBox H p)
    (a b ψ : M→ℝ)
    (P : ActualOriginalRotationChart W.dom W.metric (W.originalErnst a b ψ) (W.originalPhi a b)
      W.originalMaxwell (W.originalCorrected a b))
    (sa : ∀ x∈H.outside,∀ t,a (H.flow.eval t x)=a x)
    (sb : ∀ x∈H.outside,∀ t,b (H.flow.eval t x)=b x) :
    Nonempty (ActualBoxActionFamily W a b ψ) := by
  obtain ⟨Q⟩ := actual_create_canonical_primitive W.dom W.metric (W.originalErnst a b ψ)
    (W.originalCorrected a b) P.ernst
  refine ⟨⟨Q,?_⟩⟩
  intro s so s1
  let w := fun y=>Q.parameter y s
  have ws (i : Ix4) : ContDiffOn ℝ ∞ (fun y=>w y i) W.dom :=
    (contDiffOn_const.mul (Q.zeroSmooth i)).add (contDiffOn_const.mul (Q.halfSmooth i))
  exact actual_classification_c30r_local_action W.dom W.metric (W.originalErnst a b ψ)
    (W.originalPhi a b) W.originalMaxwell (W.originalCorrected a b) P
    (W.originalPhi_stationary a b sa sb) W.originalMaxwell_stationary s so s1 w ws
    (fun x hx=>Q.normal x hx s) (fun x hx=>Q.curl x hx s)

theorem actual_C30R_local_physical_actions_from_original_input
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ (o : ActualOrientationOn H.outside) (a b ψ : M→ℝ),
      ∀ p : H.outside,∃ W : ActualAffinePhysicalBox H p,
        (∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det) ∧
        Nonempty (ActualBoxActionFamily W a b ψ) := by
  obtain ⟨_,_,o,_,_,_,_,_,_,_,a,b,ψ,_,_,_,stat,_,charts⟩ :=
    actual_original_rotation_charts_from_normalized_input H
  refine ⟨o,a,b,ψ,fun p=>?_⟩
  obtain ⟨W,hW,P⟩ := charts p
  exact ⟨W,hW,W.localCanonicalPhysicalAction a b ψ P
    (fun y hy t=>(stat y hy t).1) (fun y hy t=>(stat y hy t).2.1)⟩

#print axioms ActualAffinePhysicalBox.localCanonicalPhysicalAction
#print axioms actual_C30R_local_physical_actions_from_original_input
end
end EMClassification.Tod3.ChartCovariance

