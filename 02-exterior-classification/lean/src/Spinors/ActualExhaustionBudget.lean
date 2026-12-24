import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-! C30R L4940–4953: a genuine nonnegative exhaustion does not assume
the integrated residual is finite. Subtracting the two matching flux
densities at finite exhaustion and passing to infinity produces its
actual integrability and quantitative global bound. -/
namespace EMClassification.Tod3.SpinRigidity

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem actual_nonnegative_exhaustion_budget {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : X→ℝ) (Fm : Measurable F) (Fn : ∀ x,0≤F x)
    (K : ℕ→Set X) (Km : ∀ n,MeasurableSet (K n)) (Kmo : Monotone K) (Ku : (⋃ n,K n)=univ)
    (iK : ∀ n,IntegrableOn F (K n) μ) (E : ℝ) (err : ℕ→ℝ)
    (lim : Tendsto err atTop (𝓝 0))
    (budget : ∀ n, (∫ x in K n,F x ∂μ) ≤ E+err n) :
    Integrable F μ ∧ (∫ x,F x ∂μ)≤E := by
  have limE : Tendsto (fun n=>E+err n) atTop (𝓝 E) := by
    simpa only [add_zero] using lim.const_add E
  have cap_e (n : ℕ) : (∫ x in K n,F x ∂μ)≤E := by
    apply ge_of_tendsto limE
    filter_upwards [eventually_ge_atTop n] with m h
    have mono := setIntegral_mono_set (iK m) (Eventually.of_forall Fn)
      (Eventually.of_forall fun x hx=>Kmo h hx)
    exact mono.trans (budget m)
  have Ep : 0≤E := (integral_nonneg Fn).trans (cap_e 0)
  let G := fun x=>ENNReal.ofReal (F x)
  let Gcap := fun n => (K n).indicator G
  have GM : Measurable G := ENNReal.measurable_ofReal.comp Fm
  have C_m (n : ℕ) : Measurable (Gcap n) := GM.indicator (Km n)
  have pos (n : ℕ) : (∫⁻ x,Gcap n x ∂μ)≤ENNReal.ofReal E := by
    have q := ENNReal.ofReal_le_ofReal (cap_e n)
    rw [ofReal_integral_eq_lintegral_ofReal (iK n) (Eventually.of_forall Fn)] at q
    rwa [←lintegral_indicator (Km n)] at q
  have mono : Monotone Gcap := by
    intro i j h x
    by_cases xi : x∈K i
    · rw [show Gcap i x=G x by exact indicator_of_mem xi _,
        show Gcap j x=G x by exact indicator_of_mem (Kmo h xi) _]
    · rw [show Gcap i x=0 by exact indicator_of_notMem xi _]
      exact zero_le
  have sup : (fun x=>⨆ n,Gcap n x)=G := by
    funext x
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases h : x∈K i
      · rw [show Gcap i x=G x by exact indicator_of_mem h _]
      · rw [show Gcap i x=0 by exact indicator_of_notMem h _]
        exact zero_le
    · have hx : x∈⋃ n,K n := by rw [Ku]; trivial
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      calc
        G x = Gcap i x := (indicator_of_mem hi _).symm
        _ ≤ _ := le_iSup (fun n=>Gcap n x) i
  have U : (∫⁻ x,G x ∂μ)≤ENNReal.ofReal E := by
    rw [←sup,lintegral_iSup_directed_of_measurable C_m mono.directed_le]
    exact iSup_le pos
  have fin : Integrable F μ := by
    refine ⟨Fm.aestronglyMeasurable,?_⟩
    change (∫⁻ x,‖F x‖ₑ ∂μ)<∞
    rw [lintegral_congr (fun x=>by
      rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Fn x)])]
    exact U.trans_lt ENNReal.ofReal_lt_top
  refine ⟨fin,?_⟩
  have Z : 0≤∫ x,F x ∂μ := integral_nonneg Fn
  have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top U
  dsimp [G] at q
  rw [←ofReal_integral_eq_lintegral_ofReal fin (Eventually.of_forall Fn),
    ENNReal.toReal_ofReal Z,ENNReal.toReal_ofReal Ep] at q
  exact q

/-- The positive quantity on the finite exhaustion is the actual
`R + 2a|J|²` integral.  This combines the two tested equalities
before taking any limit, so the volume terms need not separately
converge. -/
theorem scalar_spin_finite_exhaustion_subtraction
    {scalarVolume R J spinError smoothError coerciveCorrection scalarFlux spinFlux : ℝ}
    (scalar : scalarVolume=R+scalarFlux)
    (spin : scalarVolume+J+coerciveCorrection=spinError+smoothError+spinFlux)
    (correction : 0≤coerciveCorrection) :
    R+J≤spinError+smoothError+(spinFlux-scalarFlux) := by
  linarith only [scalar,spin,correction]

#print axioms actual_nonnegative_exhaustion_budget
#print axioms scalar_spin_finite_exhaustion_subtraction

end
end EMClassification.Tod3.SpinRigidity
