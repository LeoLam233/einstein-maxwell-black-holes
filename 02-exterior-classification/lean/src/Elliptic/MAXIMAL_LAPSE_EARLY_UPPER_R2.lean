import TOD4_REAL_GRAPH_WEAK_DIFFERENCE_R2
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! C30R maximal lapse upper bound from positive-part testing.
Testing above 1+ε permits the test to have compact support even
when the AF lapse merely tends to one. No strict maximum principle
is used for this weak first upper bound. -/
namespace EMClassification.Tod4
open Set Filter MeasureTheory
open scoped Topology Manifold
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

theorem zero_nonnegative_integral_on_open_pointwise
    (μ : Measure X) (S : Set X) (hS : IsOpen S) (hSm : MeasurableSet S)
    (f : X → ℝ) (hSupp : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0)
    (hCont : Continuous f) (hNonneg : ∀ x, 0 ≤ f x)
    (hI : IntegrableOn f S μ) (hZ : ∫ x in S,f x ∂μ = 0) :
    ∀ x ∈ S, f x=0 := by
  have hAe : ∀ᵐ y ∂μ.restrict S, f y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hNonneg) hI).mp hZ
  rw [ae_iff] at hAe
  intro x hx
  by_contra! hn
  let O : Set X := {y | 0<f y}
  have ho : IsOpen O := isOpen_lt continuous_const hCont
  have hxO : x ∈ O := lt_of_le_of_ne (hNonneg x) (Ne.symm hn)
  have hN : (μ.restrict S) (O ∩ S) = 0 :=
    measure_mono_null (fun y hy => ne_of_gt hy.1) hAe
  rw [Measure.restrict_apply' hSm,inter_assoc,inter_self] at hN
  exact (hSupp (O ∩ S) (ho.inter hS) ⟨x,hxO,hx⟩) hN

theorem maximalLapse_threshold_energy_zero
    (μ : Measure X) (L G C : X → ℝ) (l : ℝ)
    (hL : Continuous L) (hG : Continuous G) (hGS : ∀ y, 0 ≤ G y)
    (hSupport : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0)
    (hBorel : MeasurableSet {y | l<L y})
    (hI : IntegrableOn G {y | l<L y} μ)
    (hTest : (∫ y in {y | l<L y},G y ∂μ)+∫ y,C y ∂μ = 0)
    (hCE : 0 ≤ ∫ y,C y ∂μ) :
    ∀ y, l<L y → G y=0 := by
  have hS : IsOpen {y | l<L y} := isOpen_lt continuous_const hL
  have hEnergy : 0 ≤ ∫ y in {y | l<L y},G y ∂μ := integral_nonneg hGS
  have hZ : ∫ y in {y | l<L y},G y ∂μ = 0 := by linarith only [hTest,hCE,hEnergy]
  exact zero_nonnegative_integral_on_open_pointwise μ _ hS hBorel G hSupport hG hGS hI hZ

theorem zero_gradient_above_threshold_bounds
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (u : X → ℝ) (hu : Continuous u) (l : ℝ)
    (hAnchor : ∃ x, u x ≤ l)
    (hConst : ∀ y, l<u y → u =ᶠ[𝓝 y] fun _ => u y) :
    ∀ y, u y ≤ l := by
  intro y
  by_contra! hy
  let E : Set X := {z | u z=u y}
  have hE : IsClosed E := isClosed_eq hu continuous_const
  have hEo : IsOpen E := isOpen_iff_mem_nhds.mpr (fun z hz => by
    have hz' : l<u z := lt_of_lt_of_eq hy hz.symm
    filter_upwards [hConst z hz'] with w hw
    exact hw.trans hz)
  have hCl : IsClopen E := ⟨hE,hEo⟩
  have hAll : E=univ := hCl.eq_univ ⟨y,rfl⟩
  obtain ⟨x,hx⟩ := hAnchor
  have hxy : x ∈ E := by rw [hAll]; exact mem_univ _
  change u x=u y at hxy
  exact (not_lt_of_ge hx) (hy.trans_eq hxy.symm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.zero_nonnegative_integral_on_open_pointwise
#print axioms EMClassification.Tod4.maximalLapse_threshold_energy_zero
#print axioms EMClassification.Tod4.zero_gradient_above_threshold_bounds