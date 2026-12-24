import integration_tod3.SpinEndRead
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! C30R L4972–4995. Integrate the same ray error over the whole
one-unit annulus with the actual angular measure. The cylindrical
volume comparison can be applied to these specific integrals. -/
namespace EMClassification.Tod3.SpinEnd

open Set Filter MeasureTheory

noncomputable section

theorem actual_annulus_ray_budget {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {s₀ C : ℝ} (g r : Y×ℝ→ℝ)
    (G : Integrable (fun p => g p^2) (μ.prod (volume.restrict (Ioc s₀ (s₀+1)))))
    (R : Integrable (fun p => r p^2) (μ.prod (volume.restrict (Ioi s₀))))
    (rayG : ∀ y, IntegrableOn (fun s => g (y,s)^2) (Ioc s₀ (s₀+1)))
    (est : ∀ y s, s∈Ioc s₀ (s₀+1) → g (y,s)^2≤ C*(∫ l in Ioi s₀,r (y,l)^2)) :
    (∫ p,g p^2 ∂(μ.prod (volume.restrict (Ioc s₀ (s₀+1)))))≤
      C*(∫ p,r p^2 ∂(μ.prod (volume.restrict (Ioi s₀)))) := by
  rw [integral_prod _ G,integral_prod _ R,←integral_const_mul]
  have hl : (volume : Measure ℝ).real (Ioc s₀ (s₀+1))=1 := by
    simp [measureReal_def,Real.volume_Ioc]
  have gl := G.integral_prod_left
  have rl := R.integral_prod_left.const_mul C
  apply integral_mono gl rl
  intro y
  have c : IntegrableOn (fun _ : ℝ=>C*(∫ l in Ioi s₀,r (y,l)^2)) (Ioc s₀ (s₀+1)) :=
    (intervalIntegrable_const (a:=s₀) (b:=s₀+1)).1
  have bnd := setIntegral_mono_on (rayG y) c measurableSet_Ioc (est y)
  simpa [setIntegral_const,hl] using bnd

theorem actual_annulus_growth_lower {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [IsFiniteMeasure μ] {s₀ L : ℝ}
    (amp : Y×ℝ→ℝ)
    (p : 0<L)
    (G : Integrable (fun x=>amp x^2) (μ.prod (volume.restrict (Ioc s₀ (s₀+1)))))
    (ray : ∀ y,IntegrableOn (fun s=> amp (y,s)^2) (Ioc s₀ (s₀+1)))
    (point : ∀ y s, s∈Ioc s₀ (s₀+1) → L≤amp (y,s)) :
    L^2*μ.real univ ≤
      ∫ x,amp x^2 ∂(μ.prod (volume.restrict (Ioc s₀ (s₀+1)))) := by
  rw [integral_prod _ G]
  have Hv : (∫ _ : Y,L^2 ∂μ)=L^2*μ.real univ := by rw [integral_const,smul_eq_mul,mul_comm]
  rw [←Hv]
  have hl : (volume : Measure ℝ).real (Ioc s₀ (s₀+1))=1 := by
    simp [measureReal_def,Real.volume_Ioc]
  apply integral_mono (integrable_const _) G.integral_prod_left
  intro y
  have c : IntegrableOn (fun _ : ℝ=>L^2) (Ioc s₀ (s₀+1)) :=
    (intervalIntegrable_const (a:=s₀) (b:=s₀+1)).1
  have bnd := setIntegral_mono_on c (ray y) measurableSet_Ioc
    (fun s hs=> pow_le_pow_left₀ p.le (point y s hs) 2)
  simpa [setIntegral_const,hl] using bnd

#print axioms actual_annulus_ray_budget
#print axioms actual_annulus_growth_lower

end
end EMClassification.Tod3.SpinEnd
