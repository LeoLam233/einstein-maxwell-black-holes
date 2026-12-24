import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Connected.Clopen

/-! In the C30R mean-zero Poincaré proof the L² limit is constant
on each chart cube. Positive physical volume on every nonempty
open overlap forces agreement, then connectedness and the original
mean-zero constraint eliminate the limit on the same manifold. -/
namespace EMClassification.Tod4
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [PreconnectedSpace X] [Nonempty X]

theorem stationaryGraph_ae_locally_constant_glue
    (μ : Measure X) (U : ℕ → Set X) (f : X → ℝ) (c : ℕ → ℝ)
    (hOpen : ∀ i,IsOpen (U i)) (hCov : ∀ y,∃ i,y∈U i)
    (hVol : ∀ V : Set X, IsOpen V → V.Nonempty → μ V≠0)
    (hLocal : ∀ i, ∀ᵐ y ∂μ.restrict (U i), f y=c i) :
    ∃ a : ℝ, f=ᵐ[μ] fun _ => a := by
  classical
  have hAe (i : ℕ) : ∀ᵐ y ∂μ,y∈U i → f y=c i :=
    (ae_restrict_iff' (hOpen i).measurableSet).1 (hLocal i)
  have hAgree (i j : ℕ) (hIj : (U i∩U j).Nonempty) : c i=c j := by
    by_contra! hn
    have hBoth : ∀ᵐ y ∂μ,(y∈U i → f y=c i) ∧ (y∈U j → f y=c j) :=
      (hAe i).and (hAe j)
    rw [ae_iff] at hBoth
    have hN : μ (U i∩U j)=0 := by
      apply measure_mono_null _ hBoth
      intro y hy hy'
      exact hn ((hy'.1 hy.1).symm.trans (hy'.2 hy.2))
    exact (hVol (U i∩U j) ((hOpen i).inter (hOpen j)) hIj) hN
  choose ix hx using hCov
  let a := fun y => c (ix y)
  have hEqual (y : X) : a =ᶠ[𝓝 y] fun _ => a y := by
    filter_upwards [(hOpen (ix y)).eventually_mem (hx y)] with z hz
    exact hAgree (ix z) (ix y) ⟨z,hx z,hz⟩
  let y₀ := Classical.choice (inferInstance : Nonempty X)
  let S := {y | a y=a y₀}
  have hO : IsOpen S := isOpen_iff_mem_nhds.mpr (fun y hy => by
    filter_upwards [hEqual y] with z hz using hz.trans hy)
  have hCo : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr (fun y hy => by
    filter_upwards [hEqual y] with z hz
    exact fun hz' => hy (hz.symm.trans hz'))
  have hC : IsClosed S := by simpa only [compl_compl] using hCo.isClosed_compl
  have hAll : S=univ := (show IsClopen S from ⟨hC,hO⟩).eq_univ ⟨y₀,rfl⟩
  have hAall : ∀ y,a y=a y₀ := by
    intro y
    have hy : y∈S := by rw [hAll]; exact mem_univ _
    exact hy
  refine ⟨a y₀,?_⟩
  have jointly : ∀ᵐ y ∂μ,∀ i,y∈U i → f y=c i := ae_all_iff.mpr hAe
  filter_upwards [jointly] with y hy
  exact (hy (ix y) (hx y)).trans (hAall y)

theorem stationaryGraph_ae_zero_of_locally_constant_mean_zero
    (μ : Measure X) (U : ℕ → Set X) (f : X → ℝ) (c : ℕ → ℝ)
    (hOpen : ∀ i,IsOpen (U i)) (hCov : ∀ y,∃ i,y∈U i)
    (hVol : ∀ V : Set X, IsOpen V → V.Nonempty → μ V≠0)
    (hFin : μ univ ≠ ⊤) (hLocal : ∀ i, ∀ᵐ y ∂μ.restrict (U i), f y=c i)
    (hMean : (∫ y,f y ∂μ)=0) : f=ᵐ[μ] 0 := by
  obtain ⟨a,ha⟩ := stationaryGraph_ae_locally_constant_glue μ U f c hOpen hCov hVol hLocal
  have hm0 : μ univ ≠ 0 := hVol univ isOpen_univ univ_nonempty
  have hpositive : 0 < (μ univ).toReal := ENNReal.toReal_pos hm0 hFin
  have hI := integral_congr_ae ha
  rw [hMean,integral_const] at hI
  have hz : (μ univ).toReal*a=0 := by simpa [Measure.real,smul_eq_mul] using hI.symm
  have h0 : a=0 := (mul_eq_zero.mp hz).resolve_left hpositive.ne'
  change f=ᵐ[μ] fun _ => (0:ℝ)
  simpa only [h0] using ha

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraph_ae_locally_constant_glue
#print axioms EMClassification.Tod4.stationaryGraph_ae_zero_of_locally_constant_mean_zero