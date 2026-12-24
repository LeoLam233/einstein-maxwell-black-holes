import integration_tod3.StationaryMaxwellActualChart

/-! The real and imaginary parts of one actual transformed complex
two-form satisfy the original coordinate Maxwell equations. The
Hodge relation is needed on an actual chart neighbourhood, not only
at the test point. The source uses that same real field. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology
noncomputable section

def readRealTwo (P : SpaceTimeModel→Two) : Cov2 := fun x i j=>(P x i j).re
def readImagTwo (P : SpaceTimeModel→Two) : Cov2 := fun x i j=>(P x i j).im

theorem actual_re_chartPartial (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (i : Ix)
    (fd : DifferentiableAt ℝ f x) :
    chartPartial (fun y=>(f y).re) x i=(dSlot f x i).re := by
  unfold chartPartial dSlot
  have h := Complex.reCLM.hasFDerivAt.comp x fd.hasFDerivAt
  change HasFDerivAt (fun y=>(f y).re) _ x at h
  rw [h.fderiv]
  rfl

theorem actual_im_chartPartial (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (i : Ix)
    (fd : DifferentiableAt ℝ f x) :
    chartPartial (fun y=>(f y).im) x i=(dSlot f x i).im := by
  unfold chartPartial dSlot
  have h := Complex.imCLM.hasFDerivAt.comp x fd.hasFDerivAt
  change HasFDerivAt (fun y=>(f y).im) _ x at h
  rw [h.fderiv]
  rfl

theorem actual_complex_closed_gives_real_pair (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (Pd : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x)
    (Pc : dTwo (dChartTwo P x)=0) :
    (∀ i j k,exteriorDerivative (readRealTwo P) x i j k=0) ∧
    (∀ i j k,exteriorDerivative (readImagTwo P) x i j k=0) := by
  constructor
  · intro i j k
    have h := congrArg (fun C : Three=>(C i j k).re) Pc
    change (dSlot (fun y=>P y j k) x i+dSlot (fun y=>P y k i) x j+
      dSlot (fun y=>P y i j) x k).re = 0 at h
    unfold exteriorDerivative readRealTwo
    rw [actual_re_chartPartial _ x i (Pd j k),actual_re_chartPartial _ x j (Pd k i),
      actual_re_chartPartial _ x k (Pd i j)]
    simpa only [Complex.add_re] using h
  · intro i j k
    have h := congrArg (fun C : Three=>(C i j k).im) Pc
    change (dSlot (fun y=>P y j k) x i+dSlot (fun y=>P y k i) x j+
      dSlot (fun y=>P y i j) x k).im = 0 at h
    unfold exteriorDerivative readImagTwo
    rw [actual_im_chartPartial _ x i (Pd j k),actual_im_chartPartial _ x j (Pd k i),
      actual_im_chartPartial _ x k (Pd i j)]
    simpa only [Complex.add_im] using h

theorem actual_auxiliary_Maxwell_pair_on_chart (g : Cov2) (P : SpaceTimeModel→Two)
    (x : SpaceTimeModel)
    (Pd : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x)
    (Pc : dTwo (dChartTwo P x)=0)
    (actualDual : ∀ᶠ y in 𝓝 x, hodgeTwo g (readRealTwo P) y=readImagTwo P y) :
    (∀ i j k,exteriorDerivative (readRealTwo P) x i j k=0) ∧
    (∀ i j k,exteriorDerivative (hodgeTwo g (readRealTwo P)) x i j k=0) := by
  obtain ⟨h0,h1⟩ := actual_complex_closed_gives_real_pair P x Pd Pc
  refine ⟨h0,?_⟩
  intro i j k
  have hv (a b : Ix) : (fun y=>hodgeTwo g (readRealTwo P) y a b) =ᶠ[𝓝 x]
        (fun y=>readImagTwo P y a b) := actualDual.mono
          (fun _ h=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) h)
  have hp (a b c : Ix) :
      chartPartial (fun y=>hodgeTwo g (readRealTwo P) y a b) x c =
        chartPartial (fun y=>readImagTwo P y a b) x c := by
    unfold chartPartial
    rw [(hv a b).fderiv_eq]
  unfold exteriorDerivative
  rw [hp,hp,hp]
  exact h1 i j k

#print axioms actual_complex_closed_gives_real_pair
#print axioms actual_auxiliary_Maxwell_pair_on_chart
end
end EMClassification.Tod3.StationaryTransform

