import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

abbrev KillingTailPlane := ℝ × ℝ

def killingTailPlanarCurl (A : KillingTailPlane → KillingTailPlane) (x : KillingTailPlane) : ℝ :=
  (fderiv ℝ A x (1,0)).2 - (fderiv ℝ A x (0,1)).1

theorem killingTail_radialGauge_linearized (A : KillingTailPlane → KillingTailPlane)
    (hz : ∀ x, x.1 * (A x).1+x.2 * (A x).2 = 0)
    {x : KillingTailPlane} (hA : DifferentiableAt ℝ A x) (v : KillingTailPlane) :
    v.1*(A x).1+x.1*(fderiv ℝ A x v).1+
      (v.2*(A x).2+x.2*(fderiv ℝ A x v).2) = 0 := by
  let f : ℝ → KillingTailPlane := fun t => x+t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hf₀ : f 0 = x := by simp [f]
  have hA' : HasDerivAt (A ∘ f) (fderiv ℝ A x v) 0 :=
    hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf hf₀.symm
  have hf₁ : HasDerivAt (fun t => (f t).1) v.1 0 := hf.fst
  have hf₂ : HasDerivAt (fun t => (f t).2) v.2 0 := hf.snd
  have hA₁ : HasDerivAt (fun t => (A (f t)).1) (fderiv ℝ A x v).1 0 := hA'.fst
  have hA₂ : HasDerivAt (fun t => (A (f t)).2) (fderiv ℝ A x v).2 0 := hA'.snd
  have hd := (hf₁.mul hA₁).add (hf₂.mul hA₂)
  have hdz : HasDerivAt (fun t => (f t).1 * (A (f t)).1 + (f t).2 * (A (f t)).2) 0 0 := by
    convert hasDerivAt_const (0:ℝ) (0:ℝ) using 1
    funext t
    exact hz (f t)
  rw [hf₀] at hd
  have he := hd.unique hdz
  exact he

/-- The angular defect on the true radial gauge lift is controlled by
the curl, not by the full derivative of the field. This is the
differentiated radial-homotopy identity of C30R §2.3. -/
theorem killingTail_radialGauge_time_jet (A : KillingTailPlane → KillingTailPlane)
    (hz : ∀ x, x.1 * (A x).1+x.2 * (A x).2 = 0)
    (x : KillingTailPlane) (s : ℝ) (hA : DifferentiableAt ℝ A (s • x)) :
    HasDerivAt (fun t : ℝ => t • A (t • x))
      (killingTailPlanarCurl A (s • x) • (-(s*x.2),s*x.1)) s := by
  let y := s • x
  let J := fderiv ℝ A y
  have idS : HasDerivAt (fun t:ℝ=>t) 1 s := hasDerivAt_id' s
  have hv : HasDerivAt (fun t:ℝ=>t • x) x s := by
    simpa only [one_smul] using idS.smul_const x
  have hJ' : HasDerivAt (fun t:ℝ=>A (t • x)) (J x) s :=
    hA.hasFDerivAt.comp_hasDerivAt s hv
  have h : HasDerivAt (fun t : ℝ => t • A (t • x)) ((1:ℝ) • A y+s • J x) s := by
    apply (idS.smul hJ').congr_deriv
    exact add_comm _ _
  have h₁ := killingTail_radialGauge_linearized A hz hA (1,0)
  have h₂ := killingTail_radialGauge_linearized A hz hA (0,1)
  have hx : x.1 • ((1,0) : KillingTailPlane) + x.2 • ((0,1) : KillingTailPlane) = x := by
    ext <;> simp
  have hread : J x = x.1 • J (1,0)+x.2 • J (0,1) := by
    calc
      J x = J (x.1 • ((1,0) : KillingTailPlane) + x.2 • ((0,1) : KillingTailPlane)) := congrArg J hx.symm
      _ = _ := by rw [map_add,map_smul,map_smul]
  convert h using 1
  rw [one_smul,hread]
  apply Prod.ext
  · change ((J (1,0)).2-(J (0,1)).1) * (-(s*x.2)) =
      (A y).1+s*(x.1*(J (1,0)).1+x.2*(J (0,1)).1)
    change (1:ℝ)*(A y).1+(s*x.1)*(J (1,0)).1+
      (0*(A y).2+(s*x.2)*(J (1,0)).2) = 0 at h₁
    nlinarith only [h₁]
  · change ((J (1,0)).2-(J (0,1)).1) * (s*x.1) =
      (A y).2+s*(x.1*(J (1,0)).2+x.2*(J (0,1)).2)
    change (0:ℝ)*(A y).1+(s*x.1)*(J (0,1)).1+
      (1*(A y).2+(s*x.2)*(J (0,1)).2) = 0 at h₂
    nlinarith only [h₂]

end
end EMClassification
#print axioms EMClassification.killingTail_radialGauge_linearized
#print axioms EMClassification.killingTail_radialGauge_time_jet
