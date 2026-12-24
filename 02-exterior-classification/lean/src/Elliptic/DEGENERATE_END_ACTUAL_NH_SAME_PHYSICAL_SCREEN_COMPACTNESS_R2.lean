import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_SQUARE_REL_L2_R2
import TOD4_GRAPH_ACTUAL_FILLING_L2_EXTENSION_OPERATORS_R2
import integration_tod3.SpinActualFiniteChartCompactness

/-! Strong compactness of the same physical screen scalar from
a finite chart partition. Each chart can return its genuine
Lebesgue L² values to the original physical measure by the
bounded density domination, not by changing the global norm. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open EMClassification.Tod3.SpinCompactness
open scoped Topology ENNReal BigOperators
noncomputable section
variable {B ι : Type*} [MeasurableSpace B] [Fintype ι]

theorem actualNH_actual_screen_chart_has_bounded_L2_return
    (μ : Measure B) (ν : Measure (ℝ×ℝ)) (S : Set B) (SM : MeasurableSet S)
    (q : B→ℝ×ℝ) (qM : Measurable q) (C : ℝ≥0∞) (c₀ : C≠⊤)
    (dom : (μ.restrict S).map q≤C • ν) :
    ∃ R : Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 μ,
      ∀ u,(R u:B→ℝ)=ᵐ[μ] S.indicator (fun x=>u (q x)) := by
  let η := μ.restrict S
  let M : MeasurePreserving q η (η.map q) := ⟨qM,rfl⟩
  let L : Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 (η.map q) := Lp.LpToLpOfMeasureLeSMul c₀ dom
  let P := actualFillingL2ComposePreserving η (η.map q) q M
  let J := actualFillingL2ExtendZero μ S SM
  refine ⟨J.comp (P.comp L),?_⟩
  intro u
  have t : (L u : ℝ×ℝ→ℝ)=ᵐ[η.map q] (u : ℝ×ℝ→ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul c₀ dom u
  have w : (P (L u):B→ℝ)=ᵐ[η] (fun x=>u (q x)) :=
    (actualFilling_L2_compose_reads_exactly η (η.map q) q M (L u)).trans
      (M.quasiMeasurePreserving.ae_eq_comp t)
  exact (actualFilling_L2_extend_zero_reads_exactly μ S SM (P (L u))).trans
    (actualFilling_indicator_preserves_restricted_ae μ S SM _ _ w)

theorem actualNH_same_physical_screen_finite_partition_strong_L2
    (μ : Measure B) (a b M G : ι→ℝ) (G₀ : ∀ i,0≤G i)
    (u : ℕ→Lp ℝ 2 μ)
    (f fx fy : ι→ℕ→ℝ→ℝ→ℝ)
    (v : ℕ→∀ i,Lp ℝ 2 (actualNHScreenSquareMeasure (a i) (b i)))
    (R : ∀ i,Lp ℝ 2 (actualNHScreenSquareMeasure (a i) (b i))→L[ℝ] Lp ℝ 2 μ)
    (patch : ∀ n,∑ i,R i (v n i)=u n)
    (cf : ∀ i j,Continuous (fun y : ℝ×ℝ=>f i j y.1 y.2))
    (cx : ∀ i j,Continuous (fun y : ℝ×ℝ=>fx i j y.1 y.2))
    (cy : ∀ i j,Continuous (fun y : ℝ×ℝ=>fy i j y.1 y.2))
    (dx : ∀ i j x y,HasDerivAt (fun t=>f i j t y) (fx i j x y) x)
    (dy : ∀ i j x y,HasDerivAt (fun t=>f i j x t) (fy i j x y) y)
    (repr : ∀ i j,(fun y=>v j i y)=ᵐ[actualNHScreenSquareMeasure (a i) (b i)]
      (fun y=>f i j y.1 y.2))
    (hb : ∀ i j,‖v j i‖≤M i)
    (grad : ∀ i j,
      (∫ x,(fx i j x.1 x.2)^2 ∂actualNHScreenSquareMeasure (a i) (b i))+
      (∫ x,(fy i j x.1 x.2)^2 ∂actualNHScreenSquareMeasure (a i) (b i))≤G i) :
    ∃ z : Lp ℝ 2 μ,∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (u∘j) atTop (𝓝 z) := by
  have lc (i : ι) (j : ℕ→ℕ) (_J : StrictMono j) :
      ∃ (k : ℕ→ℕ) (z : Lp ℝ 2 (actualNHScreenSquareMeasure (a i) (b i))),StrictMono k ∧
        Tendsto (fun n=>v (j (k n)) i) atTop (𝓝 z) := by
    obtain ⟨z,k,K,L⟩ := actualNH_same_screen_square_strong_L2_subsequence (a i) (b i) (M i) (G i) (G₀ i)
      (f i∘j) (fx i∘j) (fy i∘j)
      (fun n=>cf i (j n)) (fun n=>cx i (j n)) (fun n=>cy i (j n))
      (fun n x y=>dx i (j n) x y) (fun n x y=>dy i (j n) x y)
      (fun n=>v (j n) i) (fun n=>repr i (j n)) (fun n=>hb i (j n)) (fun n=>grad i (j n))
    exact ⟨k,z,K,L⟩
  obtain ⟨j,z,J,L⟩ := actual_finite_chartStrong_diagonal v lc
  have L' (i : ι) : Tendsto (fun n=>R i (v (j n) i)) atTop (𝓝 (R i (z i))) :=
    (R i).continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp L i)
  refine ⟨∑ i,R i (z i),j,J,?_⟩
  have S := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _=>L' i)
  have eq : (fun n=>∑ i,R i (v (j n) i))=u∘j := funext (fun n=>patch (j n))
  rwa [eq] at S

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_actual_screen_chart_has_bounded_L2_return
#print axioms EMClassification.Tod4.actualNH_same_physical_screen_finite_partition_strong_L2
