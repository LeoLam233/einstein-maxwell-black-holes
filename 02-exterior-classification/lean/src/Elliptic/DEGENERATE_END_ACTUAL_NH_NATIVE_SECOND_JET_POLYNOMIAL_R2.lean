import TOD4_DEGENERATE_END_ACTUAL_NH_PHYSICAL_COMPONENT_JETS_CLOSED_R3

/-! Products and genuine jet germs of the same native fields.
The radial factors r and r² in the Gaussian metric are handled
as these ordinary smooth scalar products. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryPrimitive Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
variable {x : SpaceTimeModel}

theorem ActualNHScalarFirstJetConvergence.congrNativeGerm
    {f g : ℕ→SpaceTimeModel→ℝ} {F G : SpaceTimeModel→ℝ}
    (a : ActualNHScalarFirstJetConvergence x f F)
    (h : ∀ n,f n=ᶠ[𝓝 x]g n) (H : F=ᶠ[𝓝 x]G) :
    ActualNHScalarFirstJetConvergence x g G := by
  have S (n : ℕ) : DifferentiableAt ℝ (g n) x :=
    ((a.diff n).hasFDerivAt.congr_of_eventuallyEq (h n).symm).differentiableAt
  have T : DifferentiableAt ℝ G x :=
    (a.diffLimit.hasFDerivAt.congr_of_eventuallyEq H.symm).differentiableAt
  refine ⟨S,T,?_,?_⟩
  · have E : (fun n=>f n x)=(fun n=>g n x) := funext (fun n=>(h n).eq_of_nhds)
    exact E ▸ H.eq_of_nhds ▸ a.value
  · intro i
    have e (n : ℕ) : chartPartial (f n) x i=chartPartial (g n) x i := by
      change fderiv ℝ (f n) x (eAxis i)=fderiv ℝ (g n) x (eAxis i)
      rw [(h n).fderiv_eq]
    have e' : chartPartial F x i=chartPartial G x i := by
      change fderiv ℝ F x (eAxis i)=fderiv ℝ G x (eAxis i)
      rw [H.fderiv_eq]
    have Q : (fun n=>chartPartial (f n) x i)=(fun n=>chartPartial (g n) x i) := funext e
    exact Q ▸ e' ▸ a.axis i

structure ActualNHScalarSecondJetConvergence
    (x : SpaceTimeModel) (f : ℕ→SpaceTimeModel→ℝ) (F : SpaceTimeModel→ℝ) : Prop where
  smooth : ∀ n,ContDiffAt ℝ 2 (f n) x
  smoothLimit : ContDiffAt ℝ 2 F x
  first : ActualNHScalarFirstJetConvergence x f F
  axes : ∀ j,ActualNHScalarFirstJetConvergence x (fun n y=>chartPartial (f n) y j)
    (fun y=>chartPartial F y j)

private theorem actualNH_product_axis_on_original_germ
    (f g : SpaceTimeModel→ℝ) (F : ContDiffAt ℝ 2 f x) (G : ContDiffAt ℝ 2 g x) (i : Ix4) :
    (fun y=>f y*chartPartial g y i+g y*chartPartial f y i)=ᶠ[𝓝 x]
      (fun y=>chartPartial (fun z=>f z*g z) y i) := by
  filter_upwards [F.eventually (by decide),
    G.eventually (by decide)] with y Y Z
  have A := Y.differentiableAt (by norm_num)
  have B := Z.differentiableAt (by norm_num)
  change _=fderiv ℝ (f*g) y (eAxis i)
  rw [(A.hasFDerivAt.mul B.hasFDerivAt).fderiv,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,smul_eq_mul,smul_eq_mul]
  rfl

theorem ActualNHScalarSecondJetConvergence.mul
    {f g : ℕ→SpaceTimeModel→ℝ} {F G : SpaceTimeModel→ℝ}
    (a : ActualNHScalarSecondJetConvergence x f F) (b : ActualNHScalarSecondJetConvergence x g G) :
    ActualNHScalarSecondJetConvergence x (fun n y=>f n y*g n y) (fun y=>F y*G y) := by
  refine ⟨fun n=>(a.smooth n).mul (b.smooth n),a.smoothLimit.mul b.smoothLimit,
    a.first.mul b.first,?_⟩
  intro i
  exact ((a.first.mul (b.axes i)).add (b.first.mul (a.axes i))).congrNativeGerm
    (fun n=>actualNH_product_axis_on_original_germ (f n) (g n) (a.smooth n) (b.smooth n) i)
    (actualNH_product_axis_on_original_germ F G a.smoothLimit b.smoothLimit i)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualNHScalarFirstJetConvergence.congrNativeGerm
#print axioms EMClassification.Tod4.ActualNHScalarSecondJetConvergence.mul
