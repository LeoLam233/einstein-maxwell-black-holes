import C30RSeatHorizontalPhysicalParts
import C30RSeatHorizontalCovariance

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

def c30rReadOne (f : SpaceTimeModel→SpaceTimeModel) (v : SpaceTimeModel→V4) (x : SpaceTimeModel) : V4 :=
  fun i=>sectionPullOne f (fun z=>c30rGaugeOne (v z)) x (eAxis i)

theorem c30rReadOne_matrix (f : SpaceTimeModel→SpaceTimeModel) (v : SpaceTimeModel→V4)
    (x : SpaceTimeModel) (df : DifferentiableAt ℝ f x) (i : Ix4) :
    c30rReadOne f v x i=∑ j,actualChartJacobian f x j i*v (f x) j := by
  change c30rGaugeOne (v (f x)) (fderiv ℝ f x (eAxis i))=_
  unfold c30rGaugeOne
  simp only [sum_apply,smul_apply,smul_eq_mul,actual_axis_jacobian f x df]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem c30rReadStationTime (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (df : DifferentiableAt ℝ f x) (clock : fderiv ℝ f x (eAxis 0)=eAxis 0) :
    actualChartJacobian f x *ᵥ stationTime=stationTime := by
  funext i
  simp only [Matrix.mulVec,dotProduct,stationTime,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    actual_axis_jacobian f x df,clock]
  rfl

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

abbrev ActualAffinePhysicalBox.c30rU (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H) :=
  originalU (W.originalErnst Q.a Q.b Q.ψ)
abbrev ActualAffinePhysicalBox.c30rMetric (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (w : SpaceTimeModel→V4) (t : ℝ) := registeredAngleMetric W.metric (W.c30rU Q) (fun _=>w) t
abbrev ActualAffinePhysicalBox.c30rFirst (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (w : SpaceTimeModel→V4) (t : ℝ) := registeredAngleFirst (W.c30rU Q) (W.originalPhi Q.a Q.b)
    W.originalMaxwell (W.originalCorrected Q.a Q.b) (fun _=>w) t
abbrev ActualAffinePhysicalBox.c30rSecond (W : ActualAffinePhysicalBox H p) (Q : ActualNormalizedErnstPotentials H)
    (w : SpaceTimeModel→V4) (t : ℝ) := registeredAngleSecond (W.c30rU Q) (W.originalCorrected Q.a Q.b) (fun _=>w) t

/-- Re-expression of the transformed metric and two original-physics
Maxwell outputs on unrelated real flow boxes before basic gauging.
No chart needs to have the same projection onto its time-zero slice. -/
theorem c30rRotatedFieldsForeignChart
    (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q) (Q : ActualNormalizedErnstPotentials H)
    (WO : ∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (VO : ∀ x∈V.dom,0<Q.o.sign q.val (V.coordinates x)*(actualChartJacobian V.coordinates x).det)
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hx : x∈W.dom) (hy : f x∈V.dom) (df : DifferentiableAt ℝ f x)
    (read : ∀ᶠ y in 𝓝 x,W.read y=V.read (f y)) (clock : fderiv ℝ f x (eAxis 0)=eAxis 0)
    (v : SpaceTimeModel→V4) (t : ℝ) :
    let J := actualChartJacobian f x
    let ν := c30rReadOne f v
    W.c30rMetric Q ν t x=actualCoordinatePull f (V.c30rMetric Q v t) x ∧
    W.c30rFirst Q ν t x=c30rPull J (V.c30rFirst Q v t (f x)) ∧
    W.c30rSecond Q ν t x=c30rPull J (V.c30rSecond Q v t (f x)) := by
  intro J ν
  have ts : J *ᵥ stationTime=stationTime := c30rReadStationTime f x df clock
  have cv : ∀ i,ν x i=∑ j,J j i*v (f x) j := c30rReadOne_matrix f v x df
  obtain ⟨hg,he,hφ,hF,hH⟩ := c30rSameFieldsForeignChart W V Q WO VO f x hx hy df read
  let Z := V.c30rU Q (f x)
  have u : W.c30rU Q x=Z := by unfold ActualAffinePhysicalBox.c30rU originalU Z; rw [he]; rfl
  let d := registeredAngleD (V.c30rU Q) t (f x)
  have dW : registeredAngleD (W.c30rU Q) t x=d := congrArg (fun z=>Complex.normSq (chiAngle z t)) u
  let Φ := V.originalPhi Q.a Q.b (f x)
  let F := V.originalMaxwell (f x)
  let B := V.originalCorrected Q.a Q.b (f x)
  have z₁ : writtenAngleZFirst (W.c30rU Q x) (W.originalPhi Q.a Q.b x) (W.originalMaxwell x)
      (W.originalCorrected Q.a Q.b x) t=c30rPull J (writtenAngleZFirst Z Φ F B t) := by
    rw [u,hφ,hF,hH]; exact (c30rOriginalComplexOperandsChartChange J Z Φ F B t).1
  have z₂ : writtenAngleZSecond (W.c30rU Q x) (W.originalCorrected Q.a Q.b x) t=
      c30rPull J (writtenAngleZSecond Z B t) := by
    rw [u,hH]; exact (c30rOriginalComplexOperandsChartChange J Z Φ F B t).2
  refine ⟨?_,?_,?_⟩
  · change actualRankMetric (W.metric x) stationTime (ν x) (registeredAngleD (W.c30rU Q) t x)=
      J.transpose*actualRankMetric (V.metric (f x)) stationTime (v (f x)) d*J
    rw [dW,hg]; exact c30rRankMetricChartChange J stationTime (ν x) (v (f x)) d _ ts cv
  · change scaleForm (star (chiAngle (W.c30rU Q x) t)) (c30rPull (actualRankA stationTime (ν x) (registeredAngleD (W.c30rU Q) t x))
      (writtenAngleZFirst (W.c30rU Q x) (W.originalPhi Q.a Q.b x) (W.originalMaxwell x) (W.originalCorrected Q.a Q.b x) t))=_
    rw [z₁,u,dW]; exact c30rComplexRankChartChange J stationTime (ν x) (v (f x)) d _ _ ts cv
  · change scaleForm (star (chiAngle (W.c30rU Q x) t)) (c30rPull (actualRankA stationTime (ν x) (registeredAngleD (W.c30rU Q) t x))
      (writtenAngleZSecond (W.c30rU Q x) (W.originalCorrected Q.a Q.b x) t))=_
    rw [z₂,u,dW]; exact c30rComplexRankChartChange J stationTime (ν x) (v (f x)) d _ _ ts cv

#print axioms c30rRotatedFieldsForeignChart
end
end EMClassification.Tod3.ChartCovariance
