import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_MEASURED_BLOCKS_FROM_SAME_GEOMETRY_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WEAK_INVERSE_WRITTEN_OPERATOR_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_LIFTS_FOR_ALL_PHYSICAL_LOADS_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY

/-! A fixed bounded native L² inverse with its own regularized
smooth physical representatives, and fixed exact linear
operator in every true chart. The Hilbert completion is
internal; later Schauder elaboration need not unfold it. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B] [Fintype ι] [Nonempty ι]

structure ActualFillingSmoothPhysicalSolver (A H : ActualSpatialMetricAtlas B) (w : B→ℝ) where
  inverse : Lp ℝ 2 A.volume→L[ℝ] Lp ℝ 2 A.volume
  price : ℝ
  priceNonneg : 0≤price
  lift : ∀ (F : B→ℝ), ContMDiff CutModel 𝓘(ℝ) ∞ F → (∫ x,F x ∂A.volume)=0 →
    ∀ (FM : MemLp F 2 A.volume) (C : ℝ),0≤C→(∀ x,|F x|≤C)→
    ∃ u : B→ᵇℝ,ContMDiff CutModel 𝓘(ℝ) ∞ (u:B→ℝ) ∧
      (u:B→ℝ)=ᵐ[A.volume] ((inverse (FM.toLp F)):B→ℝ) ∧ (∫ x,u x ∂A.volume)=0 ∧
      Integrable (fun x=>(u x)^2) A.volume ∧ (∫ x,(u x)^2 ∂A.volume)≤(price*C)^2 ∧
      ∀ q y,y∈(A.chart q).target→
        let v := u∘(A.chart q).symm
        actualNewtonMatrixContraction (actualFillingNativeWrittenPrincipal A H w q) (graphCoreHessian v) y=
          actualGraphDriftCorrectedLoad (fun z=>actualHorizontalChartDensity (A.metric q) z*F ((A.chart q).symm z))
            (actualFillingNativeWrittenDrift A H w q) v y

set_option maxHeartbeats 2900000 in
theorem actualFilling_produce_smooth_physical_solver_with_same_fixed_native_inverse
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (HC : ∀ x,H.chart x=A.chart x)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (hq : ∀ x,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart x) (A.chart x).source)
    (TC : ∀ p s x,x∈(A.chart p).source∩(A.chart s).source→
      ContDiffAt ℝ 2 (A.transition p s) (A.chart p x))
    (p : ι→B) (β : ι→B→ℝ) (βC : ∀ k,ContMDiff CutModel 𝓘(ℝ) ∞ (β k))
    (βS : ∀ k,tsupport (β k)⊆(A.chart (p k)).source) (one : ∀ x,∑ k,(β k x)^2=1)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (sym : ∀ q y,y∈(A.chart q).target→∀ i j,((H.metric q y)⁻¹) i j=((H.metric q y)⁻¹) j i)
    (ell : ∀ q y,y∈(A.chart q).target→∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric q y)⁻¹) i j*v j*v i)) :
    Nonempty (ActualFillingSmoothPhysicalSolver A H w) := by
  classical
  let S := fun j=>tsupport (β j)
  obtain ⟨κ,κ₀,K,κK,a,SM,aM,slot,aB,aE⟩ :=
    actualFilling_native_measured_blocks_from_same_induced_inverse_and_partition A H HC w
      wS.continuous w₀ p β βS ell
  let βc := fun j=>(βC j).continuous
  let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
    (fun j=>he (p j)) β βc βS
  obtain ⟨G,R,GR,Rread⟩ := actualFilling_native_weak_inverse_with_same_written_multiplier A p
    (fun j=>he (p j)) β βC βS one S a SM aM κ K κ₀ κK aB aE
  let V := (stationaryGraphCompleteScalar D).comp R
  have weak (f : Lp ℝ 2 A.volume) := (Rread f (R f)).mpr rfl
  refine ⟨⟨V,‖R‖*Real.sqrt (A.volume.real univ),by positivity,?_⟩⟩
  intro F FS F₀ FM C C₀ Cb
  obtain ⟨u,uS,uV,u₀,uI,uP,uE⟩ := actualFilling_same_smooth_lifts_of_every_fixed_physical_load
    A H HC he hq TC p β βc βS one S a κ w wS w₀ (fun _=>Subset.rfl) slot sym ell
      G GR R weak F FS F₀ FM C C₀ Cb
  refine ⟨u,uS,uV,u₀,uI,uP.trans_eq ?_,uE⟩
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_produce_smooth_physical_solver_with_same_fixed_native_inverse
