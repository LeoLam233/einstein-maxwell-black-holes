import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_COMPACTNESS_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FULL_ZERO_KERNEL_R12
import TOD4_GRAPH_ACTUAL_FILLING_PIECEWISE_ELLIPTIC_OPERATOR_R5

/-! The actual named mean-zero weak inverse on the native
closed filling. Its Poincaré input is produced from the same
physical preconnected atlas and the actual compact mesh, and
its principal coefficient is the actual finite chart field.
The inverse is one bounded linear operator for all loads. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace ContinuousLinearMap
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
def actualFillingNativeLoadMap {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] (s : E→L[ℝ]J) :
    J→L[ℝ](E→L[ℝ]ℝ) :=
  -(((ContinuousLinearMap.compL ℝ E J ℝ).flip s).comp
    (innerSL ℝ : J→L[ℝ]J→L[ℝ]ℝ))

theorem actualFillingNativeLoadMap_eval {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] (s : E→L[ℝ]J) (f : J) (v : E) :
    actualFillingNativeLoadMap s f v= -inner ℝ f (s v) := rfl

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [PreconnectedSpace B] [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 2000000 in
omit [IsManifold CutModel ∞ B] in
theorem actualFilling_native_weak_inverse_all_same_physical_loads
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (p : ι→B)
    (he : ∀ j,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart (p j)).symm (A.chart (p j)).target)
    (β : ι→B→ℝ) (BC : ∀ j,ContMDiff CutModel 𝓘(ℝ) ∞ (β j))
    (βS : ∀ j,tsupport (β j)⊆(A.chart (p j)).source) (one : ∀ y,∑ j,(β j y)^2=1)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ)
    (Sm : ∀ k,MeasurableSet (S k)) (aM : ∀ k i j,Measurable (fun x=>a x k i j))
    (κ K : ℝ) (κ₀ : 0<κ) (κK : κ≤K)
    (ab : ∀ x k,x∈S k→∀ i j,|a x k i j|≤K)
    (aE : ∀ x k,x∈S k→∀ v : Ix3→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,a x k i j*v j*v i) :
    let μ := A.volume
    let βC := fun j=>(BC j).continuous
    let D := actualFillingNativeSmoothVariationalCore μ (fun j=>A.chart (p j)) he β βC βS
    let P := fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x)
    ∃ R : Lp ℝ 2 μ→L[ℝ] StationaryGraphCompleted D,
      ∀ f, ∀ w : StationaryGraphCompleted D,
        (∀ v : StationaryGraphCompleted D,
          (∫ x,inner ℝ (P x (stationaryGraphCompleteGradient D w x))
            (stationaryGraphCompleteGradient D v x) ∂μ)=
          -(∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D v x) ∂μ)) ↔ w=R f := by
  classical
  intro μ βC D P
  let H := StationaryGraphCompleted D
  let F := ActualFillingGradientSlots ι
  let G := Lp F 2 μ
  let L := Lp ℝ 2 μ
  let d : H→L[ℝ]G := stationaryGraphCompleteGradient D
  let s : H→L[ℝ]L := stationaryGraphCompleteScalar D
  have ker (u : H) (z : d u=0) : u=0 :=
    actualFilling_native_closed_mean_zero_kernel_is_trivial A p he β βC βS one u z
  have appr := actualFilling_native_physical_compactness_of_same_graph A p he β BC βS one
  obtain ⟨C,C₀,PC⟩ := stationaryGraph_meanZero_Poincare_of_closed_graph s d
    (stationaryGraph_complete_norm D) (stationaryGraphComplete_actual_graph_closed D) ker appr
  let M := K*∑ j : ι,∑ i : Ix3,∑ l : Ix3,‖actualFillingBlockRank j i l‖
  obtain ⟨M₀,Pa,Pb,Pe⟩ := actualFilling_chart_block_measured_uniform μ S a Sm aM κ K κ₀ κK ab aE
  let op := stationaryGraphL2Coefficient μ P Pa M M₀ Pb
  have ell (v : G) : κ*‖v‖^2 ≤ inner ℝ (op v) v :=
    stationaryGraphL2Coefficient_elliptic μ P Pa M κ M₀ Pb Pe v
  let B := closedGraphEnergyBilin d op
  let good := closedGraphEnergyBilin_coercive d op C κ C₀ κ₀ PC ell
  let Q := good.continuousLinearEquivOfBilin
  let Riesz := (InnerProductSpace.toDual ℝ H).symm
  let load : L→L[ℝ](H→L[ℝ]ℝ) := actualFillingNativeLoadMap s
  let R := Q.symm.toContinuousLinearMap.comp (Riesz.toContinuousLinearEquiv.toContinuousLinearMap.comp load)
  refine ⟨R,?_⟩
  intro f w
  have e (w v : H) :
      B w v=(∫ x,inner ℝ (P x (d w x)) (d v x) ∂μ) := by
    rw [closedGraphEnergyBilin_apply,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [stationaryGraphL2Coefficient_ae_read μ P Pa M M₀ Pb (d w)] with x hx
    rw [hx]
  have l (v : H) : load f v= -(∫ x,inner ℝ (f x) (s v x) ∂μ) := by
    change actualFillingNativeLoadMap s f v=_
    rw [actualFillingNativeLoadMap_eval]
    rw [MeasureTheory.L2.inner_def]
  have RR (v : H) : B (R f) v=load f v := by
    have q := good.continuousLinearEquivOfBilin_apply (R f) v
    change inner ℝ (Q (Q.symm (Riesz (load f)))) v=B (R f) v at q
    rw [Q.apply_symm_apply,InnerProductSpace.toDual_symm_apply] at q
    exact q.symm
  constructor
  · intro eq
    have h (v : H) : inner ℝ (Riesz (load f)) v=B w v := by
      rw [InnerProductSpace.toDual_symm_apply,e,l]
      exact (eq v).symm
    have ident := good.unique_continuousLinearEquivOfBilin h
    apply Q.injective
    change Q w=Q (Q.symm (Riesz (load f)))
    rw [Q.apply_symm_apply]
    exact ident.symm
  · rintro rfl v
    rw [←e,←l]
    exact RR v

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_weak_inverse_all_same_physical_loads