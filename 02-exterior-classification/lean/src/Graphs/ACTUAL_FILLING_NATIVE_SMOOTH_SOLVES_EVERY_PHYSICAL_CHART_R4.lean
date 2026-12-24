import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_GLOBAL_CLASSICAL_EQ_R3

/-! A single smooth physical variational solution obeys its
pointwise linearized equation on every original chart.
The fixed partition is purely an intermediate localization;
the coefficient is the same induced inverse and density. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [Fintype ι]

set_option maxHeartbeats 3400000 in
omit [IsManifold CutModel ∞ B] in
theorem actualFilling_same_smooth_weak_solution_solves_every_written_chart
    (A H : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (HC : ∀ x,H.chart x=A.chart x)
    (he : ∀ x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (hq : ∀ x,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart x) (A.chart x).source)
    (TC : ∀ p s x,x∈(A.chart p).source∩(A.chart s).source→
      ContDiffAt ℝ 2 (A.transition p s) (A.chart p x))
    (p : ι→B) (β : ι→B→ℝ) (βC : ∀ k,Continuous (β k))
    (βS : ∀ k,tsupport (β k)⊆(A.chart (p k)).source) (one : ∀ x,∑ k,(β k x)^2=1)
    (S : ι→Set B) (a : B→ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (w : B→ℝ) (wS : ContMDiff CutModel 𝓘(ℝ) ∞ w)
    (active : ∀ j,tsupport (β j)⊆S j)
    (same : ∀ x j,x∈S j→a x j=w x • ((H.metric (p j) (A.chart (p j) x))⁻¹))
    (G : Lp (ActualFillingGradientSlots ι) 2 A.volume→L[ℝ] Lp (ActualFillingGradientSlots ι) 2 A.volume)
    (opRead : ∀ v : Lp (ActualFillingGradientSlots ι) 2 A.volume,
      (G v : B→ActualFillingGradientSlots ι)=ᵐ[A.volume]
        fun x=>actualFillingBlockOperator (actualFillingChartBlock S a κ x) (v x))
    (f : Lp ℝ 2 A.volume) (f0 : (∫ x,f x ∂A.volume)=0)
    (F u : B→ℝ) (FS : ContMDiff CutModel 𝓘(ℝ) ∞ F) (uS : ContMDiff CutModel 𝓘(ℝ) ∞ u)
    (sameF : (f:B→ℝ)=ᵐ[A.volume] F)
    (U : StationaryGraphCompleted
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
        (fun j=>he (p j)) β βC βS))
    (sameU : u=ᵐ[A.volume] (stationaryGraphCompleteScalar
      (actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
        (fun j=>he (p j)) β βC βS) U : B→ℝ)) :
    let D := actualFillingNativeSmoothVariationalCore A.volume (fun j=>A.chart (p j))
      (fun j=>he (p j)) β βC βS
    (∀ V : StationaryGraphCompleted D,
      inner ℝ (G (stationaryGraphCompleteGradient D U))
        (stationaryGraphCompleteGradient D V) = -inner ℝ f (stationaryGraphCompleteScalar D V)) →
    ∀ q y,y∈(A.chart q).target→
      (∑ i : Ix3,∑ j : Ix3,chartDirectional (endUnitAxis i)
        (fun z=>actualFillingNativeWrittenPrincipal A H w q z i j*
          chartDirectional (endUnitAxis j) (u∘(A.chart q).symm) z) y)=
        actualHorizontalChartDensity (A.metric q) y*F ((A.chart q).symm y) := by
  intro D eq
  let J := actualFillingNativeLinearCurrent A H HC he TC w u wS uS
  have JF (x : B) : J.samePhysicalDiv x=F x := by
    obtain ⟨δ,δ₀,k,O,K,ks,Kc,Kn,Ks,OK,zO,bl⟩ :=
      actualFilling_same_partition_chart_has_quantitative_compact_buffer A p β βC βS one x
    let q := p k
    let y := A.chart q x
    let c := fun i j z=>actualFillingNativeWrittenPrincipal A H w q z i j
    have Ot : (O:Set SpaceModel)⊆(A.chart q).target := by
      rintro z hz
      obtain ⟨v,hv,rfl⟩ := OK hz
      exact (A.chart q).map_source (Ks hv)
    have cC (i j : Ix3) : ContDiffOn ℝ ∞ (c i j) O :=
      (actualFilling_native_written_principal_same_density_smooth A H HC w wS q (he q) i j).mono Ot
    have weak := actualFilling_same_native_variational_solution_has_original_weak_equation A H HC he
      p β βC βS one k (hq q) K Kc Kn Ks O OK δ δ₀ bl S a κ w active same c cC
      (fun _ _ _ _=>rfl) G opRead f f0 U eq
    have strong := actualFilling_native_smooth_physical_solution_original_classical_on_buffer A
      p (fun j=>he (p j)) β βC βS k K Kc Kn Ks O OK δ δ₀ bl c cC F f u FS uS sameF U sameU weak y zO
    have Jw := actualFilling_native_linear_current_div_reads_written_principal A H HC he TC w u wS uS q y (Ot zO)
    let ρ := actualHorizontalChartDensity (A.metric q) y
    have nonzero : ρ≠0 := (Real.sqrt_pos.mpr (A.metricPositive q y (Ot zO))).ne'
    change J.writtenDiv q y=_ at Jw
    change J.writtenDiv x (A.chart x x)=F x
    rw [J.same_written_div_on_overlap x q x ⟨A.memSource x,ks⟩,Jw,strong]
    rw [(A.chart q).left_inv ks]
    exact (mul_div_cancel_left₀ (F x) nonzero)
  intro q y hy
  let x := (A.chart q).symm y
  have X : x∈(A.chart q).source := (A.chart q).map_target hy
  have split := J.same_written_div_on_overlap q x x ⟨X,A.memSource x⟩
  change J.writtenDiv q (A.chart q x)=J.samePhysicalDiv x at split
  rw [(A.chart q).right_inv hy,JF x] at split
  have W := actualFilling_native_linear_current_div_reads_written_principal A H HC he TC w u wS uS q y hy
  change J.writtenDiv q y=_ at W
  rw [W] at split
  have r : actualHorizontalChartDensity (A.metric q) y≠0 :=
    (Real.sqrt_pos.mpr (A.metricPositive q y hy)).ne'
  exact ((div_eq_iff r).mp split).trans (mul_comm _ _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_smooth_weak_solution_solves_every_written_chart