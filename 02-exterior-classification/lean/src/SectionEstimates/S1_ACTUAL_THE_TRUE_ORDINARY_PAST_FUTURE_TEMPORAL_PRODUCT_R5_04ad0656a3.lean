import TOD4_TOD5_S1_ACTUAL_THE_TRUE_ORDINARY_FUTURE_SHEET_HAS_ITS_EXACT_UPPER_HEIGHT_IN_ANY_ORIGINAL_FUTURE_TEMPORAL_PRODUCT_R3
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION

open Set Filter Function Topology Metric ContinuousLinearMap
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 3000000 in
/-- The actual ordinary H⁻ supplies the lower endpoint in the
same original future temporal coordinates, not in an independently
rotated spatial chart. Time reversal is used only to pay the
endpoint theorem, then the real affine clock is reversed back. -/
theorem ClassificationInput.actualS1_original_ordinary_past_sheet_owns_its_true_smooth_lower_height_in_same_future_product
    (H : ClassificationInput (M:=M) (S:=S)) (m : M)
    (hp : m∈H.HminusClosed) (hpI : m∈chronoPast H.g H.timeDirection H.saturatedEnd)
    (e : SpaceModel×ℝ→SpaceTimeModel) (p : SpaceModel) (a : ℝ) :
    let E := extChartAt STModel m
    let z := E m
    e (p,a)=z → (∀ᶠ w in 𝓝 (p,a),ContDiffAt ℝ ∞ e w) →
    ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) z (fderiv ℝ e (p,a) (0,1)) →
    ∃ (h : SpaceModel→ℝ) (ρ₀ : ℝ),h p=a∧0<ρ₀∧
      ∀ ρ∈Ioc (0:ℝ) ρ₀,∃ r>0,
        let I := Ioo (a-ρ) (a+ρ)
        ContDiffOn ℝ ∞ h (ball p r)∧∀ y∈ball p r,
          h y∈I∧∀ t∈I,E.symm (e (y,t))∈H.outside↔h y<t := by
  intro E z eq S_e future
  let H' := H.horizonTimeReverse
  have hp' : m∈H'.HplusClosed := by rwa [H.horizonTimeReverse_future_horizon]
  have hpI' : m∈chronoFuture H'.g H'.timeDirection H'.saturatedEnd := by rwa [H.horizonTimeReverse_chronoFuture]
  let q : SpaceModel×ℝ := (p,a)
  let J : (SpaceModel×ℝ)→L[ℝ](SpaceModel×ℝ) :=
    (ContinuousLinearMap.fst ℝ SpaceModel ℝ).prod (-(ContinuousLinearMap.snd ℝ SpaceModel ℝ))
  let X : SpaceModel×ℝ→SpaceModel×ℝ := fun w=>(0,2*a)+J w
  let e' := e∘X
  have Xform (x : SpaceModel) (t : ℝ) : X (x,t)=(x,2*a-t) := by simp [X,J,sub_eq_add_neg]
  have Xq : X q=q := by
    change X (p,a)=(p,a)
    rw [Xform,show 2*a-a=a by ring]
  have e'q : e' q=z := by change e (X q)=z; rwa [Xq]
  have XS : ContDiff ℝ ∞ X := contDiff_const.add J.contDiff
  have Xt : Tendsto X (𝓝 q) (𝓝 q) := by
    have W : Tendsto X (𝓝 q) (𝓝 (X q)) := XS.continuous.continuousAt.tendsto
    rwa [Xq] at W
  have eS : ∀ᶠ w in 𝓝 q,ContDiffAt ℝ ∞ e' w :=
    (Xt.eventually S_e).mono fun w D=>D.comp w XS.contDiffAt
  have Q : HasFDerivAt e (fderiv ℝ e q) (X q) := by
    rw [Xq]
    exact (S_e.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have JD : fderiv ℝ e' q (0,1) = -fderiv ℝ e q (0,1) := by
    have C := (Q.comp q (J.hasFDerivAt.const_add (0,2*a))).fderiv
    change fderiv ℝ e' q=(fderiv ℝ e q).comp J at C
    rw [C,ContinuousLinearMap.comp_apply]
    have L : J (0,1)=-((0,1):SpaceModel×ℝ) := by simp [J]
    rw [L,map_neg]
  have reversed : ChartTimelike (coordTensor H'.g m) (writtenTime H'.timeDirection m) z (fderiv ℝ e' q (0,1)) := by
    have W : writtenTime H'.timeDirection m z= -writtenTime H.timeDirection m z := by
      let x := E.symm z
      change chartForward m x (-H.timeDirection x)= -chartForward m x (H.timeDirection x)
      rw [map_neg]
    rw [JD]
    constructor
    · change chartB (coordTensor H.g m) z (-(fderiv ℝ e q (0,1))) (-(fderiv ℝ e q (0,1)))<0
      simpa only [map_neg,neg_apply,neg_neg] using future.1
    · change chartB (coordTensor H.g m) z (-(fderiv ℝ e q (0,1))) (writtenTime H'.timeDirection m z)<0
      rw [W]
      simpa only [map_neg,neg_apply,neg_neg] using future.2
  obtain ⟨h,ρ₀,h₀,ρP,rooms⟩ := H'.actualS1_original_ordinary_future_sheet_owns_its_true_smooth_upper_height_in_new_future_product
    m hp' hpI' e' p a e'q eS reversed
  let k := fun y=>2*a-h y
  have k₀ : k p=a := by dsimp [k]; rw [h₀]; ring
  refine ⟨k,ρ₀,k₀,ρP,?_⟩
  intro ρ ρR
  obtain ⟨r,r₀,hs,V⟩ := rooms ρ ρR
  refine ⟨r,r₀,contDiffOn_const.sub hs,?_⟩
  intro y Y
  obtain ⟨hI,read⟩ := V y Y
  refine ⟨⟨by dsimp [k]; linarith only [hI.2],by dsimp [k]; linarith only [hI.1]⟩,?_⟩
  intro t T
  have T' : 2*a-t∈Ioo (a-ρ) (a+ρ) := ⟨by linarith only [T.2],by linarith only [T.1]⟩
  have Xread : e' (y,2*a-t)=e (y,t) := by
    change e (X (y,2*a-t))=_
    rw [Xform,show 2*a-(2*a-t)=t by ring]
  have R := read (2*a-t) T'
  rw [Xread,H.horizonTimeReverse_outside] at R
  exact R.trans ⟨fun L=>by dsimp [k]; linarith only [L],fun L=>by dsimp [k] at L; linarith only [L]⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_ordinary_past_sheet_owns_its_true_smooth_lower_height_in_same_future_product
