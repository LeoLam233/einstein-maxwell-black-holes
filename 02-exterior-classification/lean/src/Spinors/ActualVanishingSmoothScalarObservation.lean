import integration_tod3.SpinActualParallelScalarConnected
import integration_tod3.SpinRegularization
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! A compact annihilator is already smooth. Its original flux
inequality identifies the differential of its squared amplitude on
the whole chart, even at its zero set. No Rellich extraction is needed
for this part of C30R: Rellich is still needed for the growing tests. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory SpinRegularization
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem actual_smooth_scalar_zero_from_same_vanishing_square_budget
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    (z : ℕ→X→ℝ) (g : X→ℝ) (gC : Continuous g)
    (zM : ∀ n,Integrable (fun x=>(z n x)^2) μ)
    (zg : ∀ x,Tendsto (fun n=>z n x) atTop (𝓝 (g x)))
    (mass : Tendsto (fun n=>∫ x,(z n x)^2 ∂μ) atTop (𝓝 0)) :
    ∀ x,g x=0 := by
  let Z := fun n x=>ENNReal.ofReal ((z n x)^2)
  let G := fun x=>ENNReal.ofReal ((g x)^2)
  have hZ (n : ℕ) : AEMeasurable (Z n) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (zM n).aemeasurable
  have hG : Measurable G := ENNReal.continuous_ofReal.measurable.comp (gC.pow 2).measurable
  have gz (x : X) : Tendsto (fun n=>Z n x) atTop (𝓝 (G x)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((zg x).pow 2)
  have tm : Tendsto (fun n=>∫⁻ x,Z n x ∂μ) atTop (𝓝 0) := by
    have T := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp mass
    have T₀ : Tendsto (fun n=>ENNReal.ofReal (∫ x,(z n x)^2 ∂μ)) atTop (𝓝 0) := by
      change Tendsto (fun n=>ENNReal.ofReal (∫ x,(z n x)^2 ∂μ)) atTop
        (𝓝 (ENNReal.ofReal (0:ℝ))) at T
      rwa [ENNReal.ofReal_zero] at T
    apply T₀.congr
    intro n
    exact ofReal_integral_eq_lintegral_ofReal (zM n) (Eventually.of_forall fun x=>sq_nonneg (z n x))
  have H : (∫⁻ x,G x ∂μ)≤0 := by
    have F := lintegral_liminf_le' (u:=(atTop : Filter ℕ)) hZ
    simpa only [(gz _).liminf_eq,tm.liminf_eq] using F
  have g0 : G=ᵐ[μ] 0 := (lintegral_eq_zero_iff' hG.aemeasurable).mp (le_antisymm H bot_le)
  have a0 : g=ᵐ[μ] fun _=>0 := g0.mono fun x hx=>by
    change ENNReal.ofReal ((g x)^2)=0 at hx
    have P := ENNReal.ofReal_eq_zero.mp hx
    nlinarith only [P,sq_nonneg (g x)]
  intro x
  exact congrFun (Measure.eq_of_ae_eq a0 gC continuous_const) x

theorem actual_same_compact_smooth_amplitude_one_differential
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    (U DU E : X→ℝ) (u τ du dτ df : ℕ→X→ℝ)
    (Uc : Continuous U) (DUc : Continuous DU) (Ec : Continuous E)
    (up : ∀ n x,0≤u n x)
    (uG : ∀ x,∀ᶠ n in atTop,u n x=U x)
    (duG : ∀ x,∀ᶠ n in atTop,du n x=DU x)
    (τlim : ∀ x,Tendsto (fun n=>τ n x) atTop (𝓝 0))
    (τDlim : ∀ x,Tendsto (fun n=>dτ n x) atTop (𝓝 0))
    (uM : ∀ n,AEStronglyMeasurable (u n) μ) (τM : ∀ n,AEStronglyMeasurable (τ n) μ)
    (chain : ∀ n x,du n x+2*τ n x*dτ n x=4*(f (u n x) (τ n x))^3*df n x)
    (rM : ∀ n,Integrable (fun x=>(2*df n x-f (u n x) (τ n x)*E x)^2) μ)
    (rL : Tendsto (fun n=>∫ x,(2*df n x-f (u n x) (τ n x)*E x)^2 ∂μ) atTop (𝓝 0)) :
    ∀ x,DU x=2*U x*E x := by
  let v := fun n x=>f (u n x) (τ n x)
  let r := fun n x=>2*df n x-v n x*E x
  let c := fun n x=>2*(v n x)^3/(1+2*(v n x)^3)
  let z := fun n x=>c n x*r n x
  let V := fun x=>f (U x) 0
  let G := fun x=>(DU x-2*U x*E x)/(1+2*(V x)^3)
  have v₀ (n : ℕ) (x : X) : 0≤v n x := Real.sqrt_nonneg _
  have V₀ (x : X) : 0≤V x := Real.sqrt_nonneg _
  have p (n : ℕ) (x : X) : 0<1+2*(v n x)^3 := by
    linarith only [mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg (v₀ n x) 3)]
  have P (x : X) : 0<1+2*(V x)^3 := by
    linarith only [mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg (V₀ x) 3)]
  have c₁ (n : ℕ) (x : X) : 0≤c n x ∧ c n x≤1 := by
    unfold c
    constructor
    · exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (v₀ n x) 3)) (p n x).le
    · exact (div_le_one (p n x)).2 (by linarith)
  have vM (n : ℕ) : AEStronglyMeasurable (v n) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable ((uM n).add ((τM n).pow 2)))
  have cM (n : ℕ) : AEStronglyMeasurable (c n) μ := by
    have B : AEStronglyMeasurable (fun x=>2*(v n x)^3) μ := ((vM n).pow 3).const_mul (2:ℝ)
    exact (B.aemeasurable.div (aestronglyMeasurable_const.add B).aemeasurable).aestronglyMeasurable
  have vc (x : X) : Tendsto (fun n=>v n x) atTop (𝓝 (V x)) := by
    have T : Tendsto (fun n=>u n x) atTop (𝓝 (U x)) :=
      (tendsto_const_nhds (x:=U x) (f:=atTop)).congr' (show (fun n=>u n x)=ᶠ[atTop](fun _=>U x) from uG x).symm
    have F := Real.continuous_sqrt.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp (T.add ((τlim x).pow 2)))
    exact F
  have Zread (n : ℕ) (x : X) :
      z n x=(du n x+2*τ n x*dτ n x-2*(u n x+(τ n x)^2)*E x)/(1+2*(v n x)^3) := by
    have h₁ : du n x+2*τ n x*dτ n x=4*(v n x)^3*df n x := chain n x
    have h₂ : (v n x)^4=u n x+(τ n x)^2 := source_f_fourth (up n x)
    rw [h₁,←h₂]
    unfold z c r
    field_simp [(p n x).ne']
    ring
  have zlim (x : X) : Tendsto (fun n=>z n x) atTop (𝓝 (G x)) := by
    have Ulim : Tendsto (fun n=>u n x) atTop (𝓝 (U x)) :=
      (tendsto_const_nhds (x:=U x) (f:=atTop)).congr' (show (fun n=>u n x)=ᶠ[atTop](fun _=>U x) from uG x).symm
    have DUlim : Tendsto (fun n=>du n x) atTop (𝓝 (DU x)) :=
      (tendsto_const_nhds (x:=DU x) (f:=atTop)).congr' (show (fun n=>du n x)=ᶠ[atTop](fun _=>DU x) from duG x).symm
    have N := (DUlim.add (((τlim x).const_mul 2).mul (τDlim x))).sub
      (((Ulim.add ((τlim x).pow 2)).const_mul 2).mul_const (E x))
    have D := ((vc x).pow 3).const_mul (2:ℝ) |>.const_add 1
    have H := N.div D (P x).ne'
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at H
    change Tendsto (fun n=>(du n x+2*τ n x*dτ n x-2*(u n x+(τ n x)^2)*E x)/
      (1+2*(v n x)^3)) atTop (𝓝 (G x)) at H
    exact H.congr (fun n=>(Zread n x).symm)
  have Vc : Continuous V := Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
    (Uc.add continuous_const))
  have GC : Continuous G := ((DUc.sub ((Uc.const_mul 2).mul Ec)).div
    (continuous_const.add ((Vc.pow 3).const_mul 2)) (fun x=>(P x).ne'))
  have zr (n : ℕ) (x : X) : (z n x)^2≤(r n x)^2 := by
    have C := pow_le_pow_left₀ (c₁ n x).1 (c₁ n x).2 2
    unfold z
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (C.trans_eq (by norm_num))
  have ZI (n : ℕ) : Integrable (fun x=>(z n x)^2) μ := by
    have ZM : AEStronglyMeasurable (fun x=>(z n x)^2) μ := by
      change AEStronglyMeasurable (fun x=>(c n x*r n x)^2) μ
      simp only [mul_pow]
      exact ((cM n).pow 2).mul (rM n).aestronglyMeasurable
    exact (rM n).mono' ZM (Eventually.of_forall fun x=>
      (Real.norm_of_nonneg (sq_nonneg (z n x))).le.trans (zr n x))
  have Iz : Tendsto (fun n=>∫ x,(z n x)^2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rL
      (Eventually.of_forall fun n=>integral_nonneg (fun _=>sq_nonneg _)) ?_
    exact Eventually.of_forall (fun n=>integral_mono (ZI n) (rM n) (zr n))
  have Z := actual_smooth_scalar_zero_from_same_vanishing_square_budget z G GC ZI zlim Iz
  intro x
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (Z x)).resolve_right (P x).ne')

#print axioms actual_smooth_scalar_zero_from_same_vanishing_square_budget
#print axioms actual_same_compact_smooth_amplitude_one_differential
end
end EMClassification.Tod3.SpinClifford