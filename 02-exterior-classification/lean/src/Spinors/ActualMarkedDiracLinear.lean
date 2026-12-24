import integration_tod3.SpinActualMarkedTestSpace

/-! Genuine linearity of the physical Dirac on the concrete
smooth test family. Derivatives of the chart equalities are
taken in their open physical germs, not across chart walls. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_chartDirac_add_germ
    (F : ActualC30RMarkedSpinLift A) (p : M) (x : SpaceModel) {u v w : SpaceModel→Spin}
    (G : u=ᶠ[𝓝 x] (fun y=>v y+w y))
    (v' : ∀ a,DifferentiableAt ℝ (fun y=>v y a) x)
    (w' : ∀ a,DifferentiableAt ℝ (fun y=>w y a) x) :
    F.chartDirac p u x=F.chartDirac p v x+F.chartDirac p w x := by
  have P (i : Ix3) : actualNativeSpinPartial i u x=
      actualNativeSpinPartial i v x+actualNativeSpinPartial i w x := by
    funext a
    have h : (fun y=>u y a)=ᶠ[𝓝 x](fun y=>v y a+w y a) := G.mono (fun _ hy=>congrFun hy a)
    have J : HasFDerivAt (fun y=>v y a+w y a)
        (fderiv ℝ (fun y=>v y a) x+fderiv ℝ (fun y=>w y a) x) x :=
      (v' a).hasFDerivAt.add (w' a).hasFDerivAt
    exact congrArg (fun L : SpaceModel→L[ℝ]ℂ=>L (endUnitAxis i)) (h.fderiv_eq.trans J.fderiv)
  have h (i : Ix3) : F.frameSpinCov p i u x=F.frameSpinCov p i v x+F.frameSpinCov p i w x := by
    unfold frameSpinCov
    rw [P i,G.self_of_nhds,actual_lift_add_spin]
    abel
  unfold chartDirac
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  exact map_add (actualNativeCliffordOnSpin (actualMarkedFrameRow (F.coframe p x) i)) _ _

theorem actual_marked_chartDirac_smul_germ
    (F : ActualC30RMarkedSpinLift A) (p : M) (x : SpaceModel) (c : ℝ) {u v : SpaceModel→Spin}
    (G : u=ᶠ[𝓝 x] (fun y=>c • v y))
    (v' : ∀ a,DifferentiableAt ℝ (fun y=>v y a) x) :
    F.chartDirac p u x=c • F.chartDirac p v x := by
  have P (i : Ix3) : actualNativeSpinPartial i u x=c • actualNativeSpinPartial i v x := by
    funext a
    have h : (fun y=>u y a)=ᶠ[𝓝 x](fun y=>c • v y a) := G.mono (fun _ hy=>congrFun hy a)
    have J : HasFDerivAt (fun y=>c • v y a) (c • fderiv ℝ (fun y=>v y a) x) x :=
      (v' a).hasFDerivAt.const_smul c
    exact congrArg (fun L : SpaceModel→L[ℝ]ℂ=>L (endUnitAxis i)) (h.fderiv_eq.trans J.fderiv)
  have h (i : Ix3) : F.frameSpinCov p i u x=c • F.frameSpinCov p i v x := by
    unfold frameSpinCov
    rw [P i,G.self_of_nhds,smul_add]
    exact congrArg (fun y=>c • actualNativeSpinPartial i v x+y)
      (map_smul (actualNativeSpinLiftLinear (actualSpinSkewCoefficients (F.frameGamma p i x))) c (v x))
  unfold chartDirac
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  exact map_smul (actualNativeCliffordOnSpin (actualMarkedFrameRow (F.coframe p x) i)) c _

theorem physicalDirac_zero (F : ActualC30RMarkedSpinLift A) :
    F.physicalDirac F.realZero=F.realZero := by
  funext x
  have hx := A.memSource x
  let p : WrittenChart A x := ⟨x,hx⟩
  let y := A.chart x x
  let u := F.writtenSection F.realZero x
  have H : u=ᶠ[𝓝 y](fun _=>0) :=
    ((A.chart x).open_target.eventually_mem ((A.chart x).map_source hx)).mono
      (fun _ h=>F.writtenSection_zero_in_target x h)
  have P (i : Ix3) : actualNativeSpinPartial i u y=0 := by
    funext a
    have g : (fun w=>u w a)=ᶠ[𝓝 y](fun _ : SpaceModel=>(0:ℂ)) :=
      H.mono (fun _ e=>congrFun e a)
    unfold actualNativeSpinPartial
    rw [g.fderiv_eq,(hasFDerivAt_const (0:ℂ) y).fderiv]
    rfl
  change F.write p (F.chartDirac x u y)=F.write p 0
  congr 1
  simp [chartDirac,frameSpinCov,P,H.self_of_nhds,writtenSpinConnection,clV,cl]

theorem physicalDirac_sectionAdd
    (F : ActualC30RMarkedSpinLift A) {s t : ∀ x,F.PhysicalFiber x}
    (s' : F.C1Section s) (t' : F.C1Section t) :
    F.physicalDirac (F.sectionAdd s t)=F.sectionAdd (F.physicalDirac s) (F.physicalDirac t) := by
  funext x
  let y := A.chart x x
  let p : WrittenChart A x := ⟨x,A.memSource x⟩
  have hy : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have Eq : F.writtenSection (F.sectionAdd s t) x=ᶠ[𝓝 y]
      (fun w=>F.writtenSection s x w+F.writtenSection t x w) :=
    ((A.chart x).open_target.eventually_mem hy).mono (fun _ h=>F.writtenSection_add_in_target s t x h)
  change F.write p (F.chartDirac x (F.writtenSection (F.sectionAdd s t) x) y)=
    F.write p (F.read p (F.write p (F.chartDirac x (F.writtenSection s x) y))+
      F.read p (F.write p (F.chartDirac x (F.writtenSection t x) y)))
  rw [F.read_write_in_own_chart,F.read_write_in_own_chart,
    F.actual_marked_chartDirac_add_germ x y Eq (s' x y hy) (t' x y hy)]

theorem physicalDirac_sectionScale
    (F : ActualC30RMarkedSpinLift A) {s : ∀ x,F.PhysicalFiber x}
    (s' : F.C1Section s) (c : ℝ) :
    F.physicalDirac (F.sectionScale c s)=F.sectionScale c (F.physicalDirac s) := by
  funext x
  let y := A.chart x x
  let p : WrittenChart A x := ⟨x,A.memSource x⟩
  have hy : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have Eq : F.writtenSection (F.sectionScale c s) x=ᶠ[𝓝 y](fun w=>c • F.writtenSection s x w) :=
    ((A.chart x).open_target.eventually_mem hy).mono (fun _ h=>F.writtenSection_scale_in_target c s x h)
  change F.write p (F.chartDirac x (F.writtenSection (F.sectionScale c s) x) y)=
    F.write p (c • F.read p (F.write p (F.chartDirac x (F.writtenSection s x) y)))
  rw [F.read_write_in_own_chart,F.actual_marked_chartDirac_smul_germ x y c Eq (s' x y hy)]

#print axioms physicalDirac_zero
#print axioms physicalDirac_sectionAdd
#print axioms physicalDirac_sectionScale
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford