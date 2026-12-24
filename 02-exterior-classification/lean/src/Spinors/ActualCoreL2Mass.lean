import integration_tod3.SpinActualPeriodCellPoincare
import integration_tod3.SpinActualParallelScalarConnected
import Mathlib.MeasureTheory.Measure.OpenPos

/-! C30R L5004–13. The true norm comes from the same whole-core L²
written amplitude. Its normalized limit decides the compact and
growing tests without an upper bound on the original growing norm. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter MeasureTheory SpinWeak
open scoped Topology ENNReal
noncomputable section

def actualScalarL2Size {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X→ℝ) : ℝ :=
  Real.sqrt (∫ x,(f x)^2 ∂μ)

theorem actual_scalar_L2Size_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X→ℝ} (h : MemLp f 2 μ) :
    actualScalarL2Size μ f=‖h.toLp f‖ := by
  unfold actualScalarL2Size
  rw [←show ‖h.toLp f‖^2=∫ x,(f x)^2 ∂μ by
    simpa only [Real.norm_eq_abs,sq_abs] using actual_Lp_norm_sq_integral h]
  exact Real.sqrt_sq (norm_nonneg _)

theorem actual_scalar_strong_L2_masses {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ→X→ℝ} {q : X→ℝ} (hu : ∀ n,MemLp (u n) 2 μ)
    (hq : MemLp q 2 μ)
    (lim : Tendsto (fun n=>∫ x,(u n x-q x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>actualScalarL2Size μ (u n)) atTop (𝓝 (actualScalarL2Size μ q)) := by
  let U : ℕ→Lp ℝ 2 μ := fun n=>(hu n).toLp (u n)
  let Q : Lp ℝ 2 μ := hq.toLp q
  have H (n : ℕ) : ‖U n-Q‖^2=∫ x,(u n x-q x)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) Q,MemLp.coeFn_toLp (hu n),MemLp.coeFn_toLp hq]
      with x h a b
    change U n x=u n x at a
    change Q x=q x at b
    rw [h]
    change inner ℝ (U n x-Q x) (U n x-Q x)=(u n x-q x)^2
    rw [a,b,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hn : Tendsto (fun n=>‖U n-Q‖) atTop (𝓝 0) := by
    have L := Real.continuous_sqrt.continuousAt.tendsto.comp lim
    change Tendsto (fun n=>Real.sqrt (∫ x,(u n x-q x)^2 ∂μ)) atTop (𝓝 (Real.sqrt 0)) at L
    have E : (fun n=>Real.sqrt (∫ x,(u n x-q x)^2 ∂μ))=(fun n=>‖U n-Q‖) := by
      funext n
      rw [←H n,Real.sqrt_sq (norm_nonneg _)]
    rwa [E,Real.sqrt_zero] at L
  have UL : Tendsto U atTop (𝓝 Q) := tendsto_iff_norm_sub_tendsto_zero.mpr hn
  simpa only [U,Q,←actual_scalar_L2Size_of_memLp] using UL.norm

theorem actual_compact_unnormalize {x : ℕ→ℝ} (x₀ : ∀ n,0≤x n)
    (lim : Tendsto (fun n=>x n/(1+x n)) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have c : Tendsto (fun n=>1-x n/(1+x n)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub lim
  have out := lim.div c (one_ne_zero : (1:ℝ)≠0)
  have e (n : ℕ) : x n/(1+x n)/(1-x n/(1+x n))=x n := by
    have P : 0<1+x n := by linarith only [x₀ n]
    have F : 1-x n/(1+x n)=(1+x n)⁻¹ := by
      field_simp [P.ne']
      ring
    rw [F,div_inv_eq_mul,div_mul_cancel₀ _ P.ne']
  change Tendsto (fun n=>x n/(1+x n)/(1-x n/(1+x n))) atTop (𝓝 ((0:ℝ)/1)) at out
  simpa only [e,div_one] using out

theorem actual_growing_normalized_lower {x : ℕ→ℝ} {c L : ℝ} (cp : 0<c)
    (g : ∀ᶠ n in atTop,c≤x n)
    (lim : Tendsto (fun n=>x n/(1+x n)) atTop (𝓝 L)) : 0<L := by
  have d : 0<c/(1+c) := div_pos cp (by linarith)
  have B : c/(1+c)≤L  := ge_of_tendsto lim (g.mono fun n h=>by
    have D : 0<1+x n := by linarith
    rw [div_le_div_iff₀ (by linarith : 0<1+c) D]
    nlinarith only [h])
  exact d.trans_le B

#print axioms actual_scalar_L2Size_of_memLp
#print axioms actual_scalar_strong_L2_masses
#print axioms actual_compact_unnormalize
#print axioms actual_growing_normalized_lower
end
end EMClassification.Tod3.SpinClifford
