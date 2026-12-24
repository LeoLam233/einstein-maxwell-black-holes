import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SMOOTH_SOLVES_EVERY_PHYSICAL_CHART_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_SMOOTH_SOLUTION_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FIXED_VOLUME_L2_LOAD_PRICE

/-! Apply the very same native weak inverse to every smooth
load that will approximate a large-Hölder source. The output
remains the same L² solution on every physical chart and the
L² price uses the original compact volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [Fintype ι]

omit [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B] [T2Space B] [MeasurableSpace B]
  [BorelSpace B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_native_insert_compact_height_as_bounded
    (u : B→ℝ) (U : Continuous u) : ∃ v : B→ᵇℝ,(v:B→ℝ)=u := by
  obtain ⟨d,hd⟩ := (isCompact_univ.image U.norm).bddAbove
  have du (x : B) : ‖u x‖≤d := hd ⟨x,mem_univ _,rfl⟩
  let v : B→ᵇℝ := BoundedContinuousFunction.mkOfBound ⟨u,U⟩ (2*d)
    (fun x y=>by
      change dist (u x) (u y)≤2*d
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [du x,du y]))
  exact ⟨v,rfl⟩

theorem actualFilling_completed_mean_zero_read_from_its_own_core
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure X) [IsFiniteMeasure μ]
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)))
    (hCore : ∀ x∈D,(∫ y,stationaryGraphScalarRead x y ∂μ)=0)
    (u : StationaryGraphCompleted D) :
    (∫ y,stationaryGraphCompleteScalar D u y ∂μ)=0 := by
  let f := stationaryGraphCompleteScalar D u
  let c1 : MemLp (fun _ : X=>(1:ℝ)) 2 μ := memLp_const 1
  let one := c1.toLp _
  let T := (innerSL ℝ one).comp
    (stationaryGraphScalarRead : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)→L[ℝ] Lp ℝ 2 μ)
  have hOne : (one : X→ℝ)=ᵐ[μ] (fun _=>1) := c1.coeFn_toLp
  have H (w : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)) (hw : w∈D) : T w=0 := by
    change inner ℝ one (stationaryGraphScalarRead w)=0
    rw [MeasureTheory.L2.inner_def,←hCore w hw]
    apply integral_congr_ae
    filter_upwards [hOne] with y hy
    simp [hy]
  have hh := stationaryGraph_weakTest_closed D T H u
  change inner ℝ one f=0 at hh
  rw [MeasureTheory.L2.inner_def] at hh
  rw [←hh]
  apply integral_congr_ae
  filter_upwards [hOne] with y hy
  change f y=inner ℝ (one y) (f y)
  simp [hy]


set_option maxHeartbeats 3300000 in
theorem actualFilling_same_smooth_lifts_of_every_fixed_physical_load
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (HC : ∀ x,H.chart x=A.chart x)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (hq : ∀ x,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart x) (A.chart x).source)
    (TC : ∀ p s x,x∈(A.chart p).source∩(A.chart s).source→
      ContDiffAt ℝ 2 (A.transition p s) (A.chart p x))
    (p : ι→B) (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k))
    (βS : ∀ k,tsupport (β k)⊆(A.chart (p k)).source) (one : ∀ x,∑ k,(β k x)^2=1)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w) (w₀ : ∀ x,0<w x)
    (active : ∀ j,tsupport (β j)⊆S j)
    (same : ∀ x j,x∈S j→a x j=w x • ((H.metric (p j) (A.chart (p j) x))⁻¹))
    (sym : ∀ q y,y∈(A.chart q).target→∀ i j,((H.metric q y)⁻¹) i j=((H.metric q y)⁻¹) j i)
    (ell : ∀ q y,y∈(A.chart q).target→∀ v : SpaceModel,v≠0 →
      0<(∑ i : Ix3,∑ j : Ix3,((H.metric q y)⁻¹) i j*v j*v i))
    (G : Lp (ActualFillingGradientSlots ι) 2 A.volume→L[ℝ] Lp (ActualFillingGradientSlots ι) 2 A.volume)
    (opRead : ∀ v : Lp (ActualFillingGradientSlots ι) 2 A.volume,
      (G v : B→ActualFillingGradientSlots ι)=ᵐ[A.volume]
        fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x) (v x))
    (R : Lp ℝ 2 A.volume→L[ℝ] StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
        (fun j=>he (p j)) β βC βS)) :
    let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
      (fun j=>he (p j)) β βC βS
    (∀ f (v : StationaryGraphCompleted D),
      inner ℝ (G (stationaryGraphCompleteGradient D (R f)))
        (stationaryGraphCompleteGradient D v) = -inner ℝ f (stationaryGraphCompleteScalar D v)) →
    ∀ (F : B→ℝ), ContMDiff CutModel 𝓘(ℝ) ∞ F → (∫ x,F x ∂A.volume)=0 →
    ∀ (FP : MemLp F 2 A.volume) (C : ℝ),0≤C→(∀ x,|F x|≤C)→
    ∃ u : B→ᵇℝ,
      ContMDiff CutModel 𝓘(ℝ) ∞ (u:B→ℝ) ∧
      (u:B→ℝ)=ᵐ[A.volume] (stationaryGraphCompleteScalar D (R (FP.toLp F)) : B→ℝ) ∧
      (∫ x,u x ∂A.volume)=0 ∧
      Integrable (fun x=>(u x)^2) A.volume ∧
      (∫ x,(u x)^2 ∂A.volume)≤(‖R‖*(C*Real.sqrt (A.volume.real univ)))^2 ∧
      ∀ q y,y∈(A.chart q).target→
        let c := fun z i j=>actualFillingNativeWrittenPrincipal A H w q z i j
        let b := fun j z=>∑ i : Ix3,chartDirectional (endUnitAxis i) (fun t=>c t i j) z
        let v := u∘(A.chart q).symm
        actualNewtonMatrixContraction c (graphCoreHessian v) y=
          actualGraphDriftCorrectedLoad (fun z=>actualHorizontalChartDensity (A.metric q) z*F ((A.chart q).symm z)) b v y := by
  intro D Rw F FS F0 FM C C0 Cb
  let f := FM.toLp F
  have fE : (f:B→ℝ)=ᵐ[A.volume] F := MemLp.coeFn_toLp FM
  have f0 : (∫ x,f x ∂A.volume)=0 := (integral_congr_ae fE).trans F0
  obtain ⟨v,vC,vE⟩ := actualFilling_same_compact_variational_solution_smooth_for_original_smooth_load
    A H HC he hq p β βC βS one S a κ w wS w₀ active same sym ell G opRead f f0 F FS fE
    (R f) (Rw f)
  obtain ⟨u,ue⟩ := actualFilling_native_insert_compact_height_as_bounded v vC.continuous
  rw [←ue] at vC vE
  have U0 : (∫ x,u x ∂A.volume)=0 := by
    rw [integral_congr_ae vE]
    exact actualFilling_completed_mean_zero_read_from_its_own_core A.volume D
      (actualFilling_native_core_scalar_has_actual_zero_mean A.volume
        (fun j=>A.chart (p j)) (fun j=>he (p j)) β βC βS) (R f)
  obtain ⟨I,J⟩ := actualFilling_native_same_physical_L2_norm_price A.volume D R f u vE
  have N := actualFilling_same_fixed_volume_load_L2_sup_price A.volume F FM C C0 Cb
  have E : (∫ x,(u x)^2 ∂A.volume)≤(‖R‖*(C*Real.sqrt (A.volume.real univ)))^2 :=
    J.trans (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left N (norm_nonneg R)) 2)
  refine ⟨u,vC,vE,U0,I,E,?_⟩
  have strong := actualFilling_same_smooth_weak_solution_solves_every_written_chart A H HC he hq TC
    p β βC βS one S a κ w wS active same G opRead f f0 F u FS vC fE (R f) vE (Rw f)
  intro q y Y
  let O : Opens SpaceModel := ⟨(A.chart q).target,(A.chart q).open_target⟩
  let c := fun z i j=>actualFillingNativeWrittenPrincipal A H w q z i j
  have cC (i j : Ix3) : ContDiffOn ℝ 1 (fun z=>c z i j) O :=
    (actualFilling_native_written_principal_same_density_smooth A H HC w wS q (he q) i j).of_le (by simp)
  have qC := (actualFilling_written_scalar_smooth_on_same_chart (A.chart q) (he q) u vC).of_le
    (by simp : (2:WithTop ENat)≤(∞ : WithTop ENat))
  exact actualFilling_true_written_drift_from_same_classical_equation O c cC _ _ qC (strong q) y Y

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_insert_compact_height_as_bounded
#print axioms EMClassification.Tod4.actualFilling_same_smooth_lifts_of_every_fixed_physical_load

#print axioms EMClassification.Tod4.actualFilling_completed_mean_zero_read_from_its_own_core
