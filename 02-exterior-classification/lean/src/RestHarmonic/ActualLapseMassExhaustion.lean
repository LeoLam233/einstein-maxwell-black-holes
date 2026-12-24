import integration_tod3.RestActualLapseMassEnergyPointwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Integrate the same nonnegative lapse energy after actual
compact-cut Stokes. The vanishing inner traces and the true
outer flux are represented by the sequence of exact boundary
integrals, not by an imposed sign or finite total energy. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter MeasureTheory Function
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem rest_actual_positive_energy_of_nonzero_continuous_point
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (E : X→ℝ)
    (C : Continuous E) (N : ∀ x,0≤E x) (I : Integrable E μ)
    (A : ∃ x,0<E x) : 0<∫ x,E x ∂μ := by
  obtain ⟨x,hx⟩ := A
  have V : IsOpen {x | 0<E x} := isOpen_Ioi.preimage C
  have pos : 0<μ {x | 0<E x} := V.measure_pos μ ⟨x,hx⟩
  apply (integral_pos_iff_support_of_nonneg N I).2
  exact pos.trans_le (measure_mono (fun y hy=>ne_of_gt hy))

theorem rest_actual_lapse_nonnegative_compact_exhaustion_energy
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : ℕ→Set X) (Kₘ : ∀ n,MeasurableSet (K n))
    (mon : Monotone K) (cover : ∀ x,∃ n,x∈K n)
    (E : X→ℝ) (Eₘ : Measurable E) (E0 : ∀ x,0≤E x)
    (I : ∀ n,IntegrableOn E (K n) μ) (m : ℝ)
    (limit : Tendsto (fun n=>∫ x in K n,E x ∂μ) atTop (𝓝 m)) :
    Integrable E μ ∧ (∫ x,E x ∂μ)=m := by
  let D := fun x=>ENNReal.ofReal (E x)
  let S (n : ℕ) := (K n).indicator D
  have Dm : Measurable D := Eₘ.ennreal_ofReal
  have Sm (n : ℕ) : Measurable (S n) := Dm.indicator (Kₘ n)
  have SM : Monotone S := by
    intro i j h x
    exact indicator_le_indicator_of_subset (mon h) (fun _=>zero_le) x
  have cover' : (⨆ n,S n)=D := by
    funext x
    rw [iSup_apply]
    apply le_antisymm
    · exact iSup_le (fun n=>indicator_le_self' (fun _ _=>zero_le) _)
    · obtain ⟨n,hn⟩ := cover x
      exact (le_iSup (fun n=>S n x) n).trans_eq' (indicator_of_mem hn D)
  have LI : (∫⁻ x,D x ∂μ)=⨆ n,∫⁻ x,S n x ∂μ := by
    rw [←cover']
    simp_rw [iSup_apply]
    exact lintegral_iSup Sm SM
  have mono : Monotone (fun n=>∫⁻ x,S n x ∂μ) :=
    fun i j h=>lintegral_mono (SM h)
  have F (n : ℕ) : (∫⁻ x,S n x ∂μ)=ENNReal.ofReal (∫ x in K n,E x ∂μ) := by
    unfold S
    rw [lintegral_indicator (Kₘ n),ofReal_integral_eq_lintegral_ofReal (I n) (Eventually.of_forall E0)]
  have H := (ENNReal.continuous_ofReal.continuousAt (x:=m)).tendsto.comp limit
  have H' : Tendsto (fun n=>∫⁻ x,S n x ∂μ) atTop (𝓝 (ENNReal.ofReal m)) :=
    H.congr (fun n=>(F n).symm)
  have P : Tendsto (fun n=>∫⁻ x,S n x ∂μ) atTop (𝓝 (∫⁻ x,D x ∂μ)) := by
    rw [LI]
    exact tendsto_atTop_iSup mono
  have E' := tendsto_nhds_unique P H'
  have Ein : Integrable E μ := by
    constructor
    · exact Eₘ.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      change (∫⁻ x,ENNReal.ofReal ‖E x‖ ∂μ)<⊤
      simp_rw [Real.norm_of_nonneg (E0 _)]
      exact E'.trans_lt ENNReal.ofReal_lt_top
  have m0 : 0≤m := ge_of_tendsto limit (Eventually.of_forall (fun _=>integral_nonneg E0))
  refine ⟨Ein,?_⟩
  have v := (ofReal_integral_eq_lintegral_ofReal Ein (Eventually.of_forall E0)).trans E'
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg E0) m0).1 v

theorem rest_actual_original_positive_mass_from_same_lapse_energy
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (K : ℕ→Set X) (Kₘ : ∀ n,MeasurableSet (K n))
    (mon : Monotone K) (cover : ∀ x,∃ n,x∈K n) (E : X→ℝ)
    (C : Continuous E) (E0 : ∀ x,0≤E x) (some : ∃ x,0<E x)
    (I : ∀ n,IntegrableOn E (K n) μ) (M : ℝ)
    (boundary : ℕ→ℝ)
    (stokesSame : ∀ n,(∫ x in K n,E x ∂μ)=boundary n)
    (flux : Tendsto boundary atTop (𝓝 (4*Real.pi*M))) :
    Integrable E μ ∧ (∫ x,E x ∂μ)=4*Real.pi*M ∧ 0<M := by
  obtain ⟨hI,hE⟩ := rest_actual_lapse_nonnegative_compact_exhaustion_energy μ K Kₘ mon cover E
    C.measurable E0 I _ (flux.congr (fun n=>(stokesSame n).symm))
  have P := rest_actual_positive_energy_of_nonzero_continuous_point μ E C E0 hI some
  rw [hE] at P
  have M0 : 0<M := by
    by_contra! bad
    exact (not_le_of_gt P) (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤4*Real.pi) bad)
  exact ⟨hI,hE,M0⟩

#print axioms rest_actual_positive_energy_of_nonzero_continuous_point
#print axioms rest_actual_lapse_nonnegative_compact_exhaustion_energy
#print axioms rest_actual_original_positive_mass_from_same_lapse_energy
end
end EMClassification.Tod3.RestHarmonic
