import C30RLead14SameTemporalFillingSeed
import C30RLead14SameFilledADMLorentzFamilyR3
import C30RLead14ActualSmoothFillingOpens

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The true single compact filling in its actual temporal clock pays
all data required by the static start and the original open branch,
including the Lorentz frames for all values of its own ADM shear.
There is no externally supplied family of graphs or field at zero. -/
theorem c30rLead14_one_temporal_filled_stationary_metric_constructs_and_opens_its_own_normalized_graph_branch
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (g : B→SpaceModel→Matrix Ix4 Ix4 ℝ)
    (gS : ∀ p i j,ContDiffOn ℝ ∞ (fun x=>g p x i j) (A.chart p).target)
    (gN : ∀ p y,y∈(A.chart p).target→(g p y).det<0)
    (gSym : ∀ p y,y∈(A.chart p).target→(g p y).transpose=g p y)
    (time : ∀ p y,y∈(A.chart p).target→(g p y)⁻¹ 0 0<0)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (cov : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      let C := actualFillingStationaryBlock (actualSpatialJacobian (A.transition p q) (A.chart p x))
      g p (A.chart p x)=C.transpose*g q (A.chart q x)*C)
    (signature : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (g p y) a b=graphMinkowskiPair (J a) (J b))
    (x₀ : B) :
    ∃ D : ActualFillingNativeADMAtlas A,
      (∀ p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=g p y) ∧
      (∀ s p y,y∈(A.chart p).target→((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0<0) ∧
      (∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
          graphMinkowskiPair (J a) (J b)) ∧
      C30RLead14SmoothActualFilledMaximalHeight A D x₀ 0 ∧
      ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A D x₀ s→
        ∀ᶠ t in 𝓝 s,C30RLead14SmoothActualFilledMaximalHeight A D x₀ t := by
  obtain ⟨D,S,_,one,F,C,_,_,_,_,_⟩ :=
    c30rLead14_the_same_physical_temporal_filling_generates_its_true_homotopy_and_maximal_seed
      A g gS gN gSym time tr cov
  have T (s : ℝ) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0<0 :=
    (F s p y Y).symm ▸ time p y Y
  have Lor := c30rLead14_one_real_filled_Lorentz_metric_pays_the_entire_ADM_family_signature
    A D 1 (fun p y Y=>by rw [one]; exact signature p y Y)
  have Op := c30rLead14_same_static_filled_equation_starts_and_opens_its_smooth_maximal_solubility
    A D he hq Lor (T 0) C x₀
  exact ⟨D,one,T,Lor,Op.1,Op.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_one_temporal_filled_stationary_metric_constructs_and_opens_its_own_normalized_graph_branch
