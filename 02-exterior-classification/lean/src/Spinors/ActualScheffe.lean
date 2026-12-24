import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! L¹ convergence under mass and almost-everywhere convergence for
positive mollifications. The mass equality replaces any uniform
pointwise bound on the mollified weak derivatives. -/
namespace EMClassification.Tod3.SpinWeak
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem actual_scheffe_L1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ→X→ℝ) (g : X→ℝ)
    (hf : ∀ n,Integrable (f n) μ) (hg : Integrable g μ)
    (fp : ∀ n,∀ᵐ x ∂μ,0≤f n x) (gp : ∀ᵐ x ∂μ,0≤g x)
    (ha : ∀ᵐ x ∂μ,Tendsto (fun n=>f n x) atTop (𝓝 (g x)))
    (hm : Tendsto (fun n=>∫ x,f n x ∂μ) atTop (𝓝 (∫ x,g x ∂μ))) :
    Tendsto (fun n=>∫ x,|f n x-g x| ∂μ) atTop (𝓝 0) := by
  let b := fun n x=>min (f n x) (g x)
  have bMe (n : ℕ) : AEStronglyMeasurable (b n) μ :=
    ((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable
  have bB (n : ℕ) : ∀ᵐ x ∂μ,‖b n x‖≤g x := by
    filter_upwards [fp n,gp] with x fx gx
    change |min (f n x) (g x)|≤g x
    rw [abs_of_nonneg (le_min fx gx)]
    exact min_le_right _ _
  have bI (n : ℕ) : Integrable (b n) μ := hg.mono' (bMe n) (bB n)
  have bL : ∀ᵐ x ∂μ,Tendsto (fun n=>b n x) atTop (𝓝 (g x)) := ha.mono (fun x hx=>by
    simpa only [b,min_self] using hx.min (tendsto_const_nhds (x:=g x) (f:=atTop)))
  have L := tendsto_integral_of_dominated_convergence g bMe hg bB bL
  have base := (hm.add (tendsto_const_nhds (x:=∫ x,g x ∂μ) (f:=atTop))).sub (L.const_mul 2)
  have hlim : (∫ x,g x ∂μ)+(∫ x,g x ∂μ)-2*(∫ x,g x ∂μ)=0 := by ring
  rw [hlim] at base
  refine base.congr (fun n=>?_ )
  have hformula (x : X) : |f n x-g x|=(f n x+g x)-2*b n x := by
    by_cases q : f n x≤g x
    · simp only [b,abs_of_nonpos (sub_nonpos.mpr q),min_eq_left q]
      ring
    · simp only [b,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge q)),min_eq_right (le_of_not_ge q)]
      ring
  simp_rw [hformula]
  change _=(∫ x,(f n+g) x-2*b n x ∂μ)
  have Hsum : (∫ x,(f n+g) x ∂μ)=(∫ x,f n x ∂μ)+(∫ x,g x ∂μ) := integral_add (hf n) hg
  rw [integral_sub ((hf n).add hg) ((bI n).const_mul 2),Hsum,integral_const_mul]

#print axioms actual_scheffe_L1
end
end EMClassification.Tod3.SpinWeak

