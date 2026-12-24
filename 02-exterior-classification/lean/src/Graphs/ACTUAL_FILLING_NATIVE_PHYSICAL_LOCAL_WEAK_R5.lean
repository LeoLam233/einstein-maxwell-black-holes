import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_CORE_ENERGY_INTEGRAL_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_CORE_FLUX_CHART_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_INSERTED_L2_LOAD_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ROUGH_GRADIENT_L2_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_VARIATIONAL_READ_R3

/-! Read one original physical inverse in one actual chart. The
closed Hilbert test is not a second PDE: the chart energy and
the energy of the inserted original test agree on every smooth
height, and hence on the actual completed solution. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 2800000 in
theorem actualFilling_same_native_variational_solution_has_original_weak_equation
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (HC : ∀ x,H.chart x=A.chart x)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (p : ι→B) (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k))
    (βS : ∀ k,tsupport (β k)⊆(A.chart (p k)).source) (one : ∀ x,∑ k,(β k x)^2=1)
    (k : ι)
    (hq : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart (p k)) (A.chart (p k)).source)
    (K : Set B) (Kc : IsCompact K) (Kn : K.Nonempty) (Ks : K⊆(A.chart (p k)).source)
    (O : Opens SpaceModel) (OK : (O:Set SpaceModel)⊆(A.chart (p k)) '' K)
    (δ : ℝ) (δ₀ : 0<δ) (bLower : ∀ y∈O,δ≤|β k ((A.chart (p k)).symm y)|)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (w : B→ℝ) (active : ∀ j,tsupport (β j)⊆S j)
    (same : ∀ x j,x∈S j→a x j=w x • ((H.metric (p j) (A.chart (p j) x))⁻¹))
    (c : Ix3→Ix3→SpaceModel→ℝ) (cC : ∀ i j,ContDiffOn ℝ ∞ (c i j) O)
    (sameC : ∀ y∈O,∀ i j,
      c i j y=actualHorizontalChartDensity (A.metric (p k)) y*w ((A.chart (p k)).symm y)*
        ((H.metric (p k) y)⁻¹) i j)
    (GradOp : Lp (ActualFillingGradientSlots ι) 2 A.volume→L[ℝ]
      Lp (ActualFillingGradientSlots ι) 2 A.volume)
    (opRead : ∀ v : Lp (ActualFillingGradientSlots ι) 2 A.volume,
      (GradOp v : B→ActualFillingGradientSlots ι)=ᵐ[A.volume]
        fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x) (v x))
    (f : Lp ℝ 2 A.volume) (f0 : (∫ x,f x ∂A.volume)=0)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
        (fun j=>he (p j)) β βC βS)) :
    let μ := A.volume
    let e := fun j=>A.chart (p j)
    let D := actualFillingNativeSmoothVariationalCore μ e (fun j=>he (p j)) β βC βS
    let g := fun i y=>stationaryGraphCompleteGradient D U ((e k).symm y) (k,i)/β k ((e k).symm y)
    (∀ V : StationaryGraphCompleted D,
      inner ℝ (GradOp (stationaryGraphCompleteGradient D U))
        (stationaryGraphCompleteGradient D V) = -inner ℝ f (stationaryGraphCompleteScalar D V)) →
    ∀ φ,SmoothLocalTest O φ→
      (∫ y,∑ j : Ix3,∑ i : Ix3,(c i j y*chartDirectional (endUnitAxis i) φ y)*g j y)=
        -(∫ y,φ y*(actualHorizontalChartDensity (A.metric (p k)) y*f ((e k).symm y))) := by
  classical
  intro μ e D g equ
  let b := β k ∘ (e k).symm
  have Ot : (O:Set SpaceModel)⊆(e k).target := fun y hy=>by
    obtain ⟨x,hx,rfl⟩ := OK hy
    exact (e k).map_source (Ks hx)
  have bC : ContinuousOn b O :=
    ((βC k).comp_continuousOn (e k).continuousOn_symm).mono Ot
  have b0 (y : SpaceModel) (hy : y∈O) : b y≠0 := abs_pos.mp (δ₀.trans_le (bLower y hy))
  have locals (W : Lp (ActualFillingGradientSlots ι) 2 μ) (i : Ix3) :
       LocallyIntegrableOn (fun y=>W ((e k).symm y) (k,i)/b y) O volume :=
    (actualFilling_native_divided_physical_gradient_locally_L2 A (p k) K Kc Kn Ks O OK
      b bC δ δ₀ bLower W k i).2
  let Tests := {φ : SpaceModel→ℝ // SmoothLocalTest O φ}
  let Q := fun φ : Tests=>
    (⟨actualFillingSubtractPhysicalMean μ (actualFillingZeroLift (e k) φ.val),
      actualFilling_native_compact_test_is_member_of_actual_smooth_mean_zero_core A (p k)
        hq O Ot φ.val φ.property⟩ : actualFillingSmoothMeanZeroCore μ)
  let test := fun φ : Tests=>actualFillingNativeInsertSmoothTest μ e (fun j=>he (p j)) β βC βS (Q φ)
  let src := fun y=>actualHorizontalChartDensity (A.metric (p k)) y*f ((e k).symm y)
  have J (φ : Tests) := actualFilling_native_actual_flux_probe_reads_all_same_gradients
    A (p k) O Ot k b φ.val bC b0 φ.property (fun j i=>c i j) (fun j i=>cC i j)
  choose probe P using J
  have energy (φ : Tests) (t : StationaryGraphHilbertPair (Lp ℝ 2 μ)
      (Lp (ActualFillingGradientSlots ι) 2 μ)) (ht : t∈D) :
      inner ℝ (GradOp (stationaryGraphGradientRead t)) (stationaryGraphCompleteGradient D (test φ))=
        inner ℝ (probe φ) (stationaryGraphGradientRead t) := by
    obtain ⟨u,uS,_,_,uG⟩ := actualFilling_native_core_reads_same_height μ e
      (fun j=>he (p j)) β βC βS t ht
    have φG := (actualFilling_native_insert_smooth_test_same_original_reads μ e
      (fun j=>he (p j)) β βC βS (Q φ)).2
    have wr := actualFilling_native_smooth_core_energy_is_exact_written_integral A H HC he
      p β βS one u uS (p k) hq O Ot φ.val φ.property S a κ w active same c cC sameC
    have pr := actualFilling_native_core_flux_probe_reads_same_smooth_gradient A p k β K Kc Kn Ks
      O OK b0 u ((stationaryGraphGradientRead t : Lp (ActualFillingGradientSlots ι) 2 μ) :
         B→ActualFillingGradientSlots ι) uG φ.val φ.property c
    have E₂ :
        inner ℝ (probe φ) (stationaryGraphGradientRead t)=
          ∫ y,∑ j : Ix3,∑ i : Ix3,(c i j y*chartDirectional (endUnitAxis i) φ.val y)*
            ((stationaryGraphGradientRead t : Lp (ActualFillingGradientSlots ι) 2 μ)
              ((e k).symm y) (k,j)/β k ((e k).symm y)) := by
      rw [MeasureTheory.L2.inner_def]
      exact P φ (stationaryGraphGradientRead t) (locals (stationaryGraphGradientRead t))
    rw [E₂,pr,←wr,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [opRead (stationaryGraphGradientRead t),uG,φG] with x xO xU xV
    rw [xO,xU]
    change inner ℝ _ (stationaryGraphCompleteGradient D (test φ) x)=_
    exact congrArg (fun y : ActualFillingGradientSlots ι=>inner ℝ _ y) xV
  have source (φ : Tests) :
      (∫ x,inner ℝ (f x) (stationaryGraphCompleteScalar D (test φ) x) ∂μ)=∫ y,φ.val y*src y :=
    actualFilling_native_inserted_L2_load_exact_written_source A e (fun j=>he (p j))
      β βC βS (p k) hq O Ot φ.val φ.property f f0
  let flux := fun (φ : SpaceModel→ℝ) y=>∑ j : Ix3,∑ i : Ix3,
    (c i j y*chartDirectional (endUnitAxis i) φ y)*g j y
  exact actualFilling_native_variational_output_same_local_weak_source μ volume D GradOp U f O
    src flux test probe energy source (fun φ=>P φ _ (locals _)) equ

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_native_variational_solution_has_original_weak_equation