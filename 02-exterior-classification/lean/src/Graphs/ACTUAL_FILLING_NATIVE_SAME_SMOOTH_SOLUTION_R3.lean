import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_LOCAL_WEAK_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FULL_CHART_H1
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_PRINCIPAL_SMOOTH_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_FORCED_LOCAL_REPRESENTATIVE_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_SMOOTH_READBACK_R2
import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SAME_SMOOTH_L2_R2
import TOD4_GRAPH_ACTUAL_FILLING_PARTITION_QUANTITATIVE_BUFFER_R3

/-! All local regular solutions of the actual compact filling
linearization represent one pre-existing native variational
height. The physical atlas and its fixed reference measure
supply both the chart localization and the final smooth glue. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 3700000 in
theorem actualFilling_same_compact_variational_solution_smooth_for_original_smooth_load
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (HC : ∀ x,H.chart x=A.chart x)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (hq : ∀ x,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart x) (A.chart x).source)
    (p : ι→B) (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k))
    (βS : ∀ k,tsupport (β k)⊆(A.chart (p k)).source) (one : ∀ x,∑ k,(β k x)^2=1)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (active : ∀ j,tsupport (β j)⊆S j)
    (same : ∀ x j,x∈S j→a x j=w x • ((H.metric (p j) (A.chart (p j) x))⁻¹))
    (sym : ∀ q y,y∈(A.chart q).target→∀ i j,((H.metric q y)⁻¹) i j=((H.metric q y)⁻¹) j i)
    (ell : ∀ q y,y∈(A.chart q).target→∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric q y)⁻¹) i j*v j*v i))
    (GradOp : Lp (ActualFillingGradientSlots ι) 2 A.volume→L[ℝ]
      Lp (ActualFillingGradientSlots ι) 2 A.volume)
    (opRead : ∀ v : Lp (ActualFillingGradientSlots ι) 2 A.volume,
      (GradOp v : B→ActualFillingGradientSlots ι)=ᵐ[A.volume]
        fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x) (v x))
    (f : Lp ℝ 2 A.volume) (f0 : (∫ x,f x ∂A.volume)=0)
    (F : B→ℝ) (FS : ContMDiff CutModel 𝓘(ℝ) ∞ F) (sameF : (f:B→ℝ)=ᵐ[A.volume] F)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
        (fun j=>he (p j)) β βC βS)) :
    let μ := A.volume
    let e := fun j=>A.chart (p j)
    let D := actualFillingNativeSmoothVariationalCore μ e (fun j=>he (p j)) β βC βS
    (∀ V : StationaryGraphCompleted D,
      inner ℝ (GradOp (stationaryGraphCompleteGradient D U))
        (stationaryGraphCompleteGradient D V) = -inner ℝ f (stationaryGraphCompleteScalar D V)) →
    ∃ u : B→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ u ∧ u=ᵐ[μ] (stationaryGraphCompleteScalar D U : B→ℝ) := by
  classical
  intro μ e D sameEq
  let u := (stationaryGraphCompleteScalar D U : B→ℝ)
  have localized : ∀ x : B,∃ O : Opens B,x∈O ∧ ∃ y : B→ℝ,
      ContMDiffOn CutModel 𝓘(ℝ) ∞ y O ∧ y=ᵐ[μ.restrict O] u := by
    intro x
    obtain ⟨δ,δ₀,k,O,K,ks,Kc,Kn,Ks,OK,zO,bl⟩ :=
      actualFilling_same_partition_chart_has_quantitative_compact_buffer A p β βC βS one x
    let q := p k
    let g := fun j y=>stationaryGraphCompleteGradient D U ((e k).symm y) (k,j)/β k ((e k).symm y)
    let c := fun i j y=>actualFillingNativeWrittenPrincipal A H w q y i j
    let ρ := actualHorizontalChartDensity (A.metric q)
    let fLoc := fun y=>ρ y*F ((e k).symm y)
    have Ot : (O:Set SpaceModel)⊆(e k).target := by
      rintro y hy
      obtain ⟨x',hx',rfl⟩ := OK hy
      exact (e k).map_source (Ks hx')
    have cC (i j : Ix3) : ContDiffOn ℝ ∞ (c i j) O :=
      (actualFilling_native_written_principal_same_density_smooth A H HC w wS q (he q) i j).mono Ot
    have cS (y : SpaceModel) (hy : y∈O) (i j : Ix3) : c i j y=c j i y := by
      change (ρ y*w ((e k).symm y))*((H.metric q y)⁻¹) i j=
        (ρ y*w ((e k).symm y))*((H.metric q y)⁻¹) j i
      rw [sym q y (Ot hy)]
    obtain ⟨ℓ,ℓ₀,cE⟩ := actualFilling_native_written_principal_positive_uniform_on_actual_buffer
      A H HC w wS w₀ q (he q) K Kc Ks (ell q)
    have fLocS : ContDiffOn ℝ ∞ fLoc O := by
      have Z : ContDiffOn ℝ ∞ ρ (e k).target :=
        (actualMatrix_det_contDiffOn (e k).target (A.metric q) (A.metricSmooth q)).sqrt
          (fun y hy=>(A.metricPositive q y hy).ne')
      exact (Z.mul (actualFilling_written_scalar_smooth_on_same_chart (e k) (he q) F FS)).mono Ot
    obtain ⟨finite,uL,gL,du⟩ :=
      actualFilling_native_same_buffer_full_written_H1 A p (fun j=>he (p j)) β βC βS k K Kc Kn Ks O OK
        δ δ₀ bl U
    have lhs := actualFilling_same_native_variational_solution_has_original_weak_equation A H HC he
      p β βC βS one k (hq q) K Kc Kn Ks O OK δ δ₀ bl S a κ w active same c cC
      (fun _ _ _ _=>rfl) GradOp opRead f f0 U sameEq
    have weak (φ : SpaceModel→ℝ) (T : SmoothLocalTest O φ) :
        (∫ y,∑ j : Ix3,∑ i : Ix3,(c i j y*chartDirectional (endUnitAxis i) φ y)*g j y)=
          -(∫ y,φ y*fLoc y) := by
      have Q := lhs φ T
      rw [actualFilling_native_written_test_pass_to_same_physical_load_representative A q K Kc Kn Ks
        O OK f F sameF φ T] at Q
      exact Q
    obtain ⟨V,zV,Vt,v,vS,vEq⟩ := actualFilling_native_smooth_forced_local_representative O (e k x)
      zO finite c cC cS ℓ ℓ₀ (fun y hy v=>cE y (OK hy) v) (u∘(e k).symm) fLoc g uL gL fLocS du weak
    exact actualFilling_native_smooth_written_height_returns_same_physical_AE A q x ks (hq q) V
      (Vt.trans Ot) zV u (Lp.stronglyMeasurable (stationaryGraphCompleteScalar D U)).measurable v vS vEq
  obtain ⟨Q,QS,QE,_⟩ := actualGraph_closed_filling_same_smooth_L2 A u localized
  exact ⟨Q,QS,QE⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_compact_variational_solution_smooth_for_original_smooth_load