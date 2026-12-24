import C30RTod5TheFixedOrdinaryGaussianCapTakesItsAngularMetricAndSignedDriftFromTheVerySameOriginalZeroAxisR3
import C30RTod5TheTrueMixedRindlerMetricAtTheRealOrCompletedAxisSuppliesItsSmoothSymmetricPositiveMaterialScreenR2
import C30RTod5TheExactTransverseMixedRindlerModelOfAnActualPositiveScreenHasItsPhysicalNegativeDeterminantAndAbsoluteInverseClock
import C30RSeatEndsTheTrueMaterialScreenOfEachNormalizedPhysicalGeneratorIsItsOwnTimeZeroAngularMetricAtEveryPointOfTheWholeOldHorizonSheetR2
import C30RTod5TheActualOrdinaryPositiveGaussianPeriodStepPaysBothItsUniformPhysicalGramAndItsTimeColumnWithEitherOrientation

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix Metric ContinuousLinearMap C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "P3" => (RModel.prod PC)
local notation "E" => SpaceTimeModel

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- This uses the same original time-zero material event and both of
its actual angular derivatives. All material times read the same
written angular screen; the model installed in the cap cannot
replace these derivatives by an independent coordinate metric. -/
theorem c30rTod5_the_same_actual_ordinary_gaussian_screen_reads_both_original_tangent_axes_of_its_measured_fixed_cap
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
    (V:ℝ×C→M)(J:ℝ→ℝ×C→M)
    (zero:∀u,J 0 u=V u)(vs:ContMDiff P3 STModel ∞ V)
    (Xcap:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (γeq:Xcap.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V)
    (i:C)(κ T ret δ:ℝ)(dp:0<δ)
    (O:Set Ω)(sub:O⊆(chartAt Ω i).target)
    (letX:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H
      (fun q:ℝ×ℝ×Ω=>J q.1 (q.2.1,(chartAt Ω i).symm q.2.2)) κ T ret δ O)
    (jets:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H
      (fun q:ℝ×ℝ×Ω=>J q.1 (q.2.1,(chartAt Ω i).symm q.2.2)) κ δ O):
    let e:=chartAt Ω i
    let K:=actualSingleNullCollarRead
    let X:=fun q:ℝ×ℝ×Ω=>J q.1 (q.2.1,e.symm q.2.2)
    let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
    let γ:=c30rTod5LiteralAngularGramWrittenIn Xcap.γ e
    ∀z:E,axisRead 1 z∈Ioo (0:ℝ) δ → (K z).2.2∈O →
      let f:=g (gncActualRadialFoot z)
      positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3)=
        c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (K z).2.2) :=by
  classical
  intro e K X g γ z zr za f
  let b:Ω:=(K z).2.2
  let L:=c30rTod5GenuineMixedAngularInjection
  let y:=e.symm b
  have bt:b∈e.target:=sub za
  have zs:z∈K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)):=by
    exact ⟨⟨(neg_lt_zero.mpr dp).trans zr.1,zr.2⟩,mem_univ _,za⟩
  have ft:=the_original_normalized_Gaussian_screen_at_every_material_time_is_the_same_time_zero_metric_of_the_same_collar_label
    H X κ T ret δ O letX jets z zs
  have inj(p:Ω):K (L p)=(0,0,p):=by
    rw [show L p=p.1 • eAxis 2+p.2 • eAxis 3 from rfl,map_add,map_smul,map_smul]
    change (p.1 • (0:ℝ) + p.2 • 0,p.1 • (0:ℝ) + p.2 • 0,
      p.1 • (1:ℝ)+p.2 • 0,p.1 • (0:ℝ)+p.2 • 1)=(0,0,p)
    rcases p with ⟨a,b⟩
    simp
  have loc:actualNHReferenceRadialScaleCL 0 z=L b:=by
    apply PiLp.ext
    intro a
    fin_cases a <;> simp [L,b,K,c30rTod5GenuineMixedAngularInjection,actualNHReferenceRadialScaleCL,actualSingleNullCollarRead,axisRead,eAxis] <;> rfl
  have reg:MDifferentiableAt STModel STModel (X∘K) (L b):=by
    have B:L b∈K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO)):=by
      change K (L b)∈(Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
      rw [inj]
      exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,za⟩
    have B':PhysicalRegularAt (X∘K) (L b):=(letX.1.2.2.2.1 (L b) B).1
    exact B'.1.mdifferentiableAt (by simp)
  let A(p:Ω):ℝ×C:=(0,e.symm p)
  let A':Ω→L[ℝ]ℝ×Ω:=(0:Ω→L[ℝ]ℝ).prod (mfderiv PC PC e.symm b)
  have hA:HasMFDerivAt PC P3 A b A':=
    (hasMFDerivAt_const (I:=PC) (I':=RModel) (0:ℝ) b).prodMk
      (((contMDiffOn_chart_symm (I:=PC) (n:=∞) (x:=i)).contMDiffAt (e.open_target.mem_nhds bt)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hL:HasMFDerivAt PC STModel L b L:=L.hasFDerivAt.hasMFDerivAt
  have letters : ((X ∘ K) ∘ L : Ω → M) = V ∘ A := by
    funext p
    change X (K (L p))=V (A p)
    rw [inj]
    exact zero (A p)
  have dA:HasMFDerivAt PC STModel (V∘A) b ((mfderiv P3 STModel V (A b)).comp A'):=
    (vs.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp b hA
  have col(p:Ω):mfderiv STModel STModel (X∘K) (L b) (L p)=
      mfderiv P3 STModel V (0,y) (0,mfderiv PC PC e.symm b p):=by
    have h:=mfderiv_comp_apply (I:=PC) (I':=STModel) (I'':=STModel) b reg hL.mdifferentiableAt p
    rw [letters,dA.mfderiv,hL.mfderiv] at h
    exact h.symm
  have point:(X∘K) (L b)=V (0,y):=by
    change X (K (L b))=_
    rw [inj]
    exact zero (0,y)
  let e₀:Ω:=(1,0)
  let e₁:Ω:=(0,1)
  have l₀:L e₀=eAxis 2:=by simp [L,e₀,c30rTod5GenuineMixedAngularInjection]
  have l₁:L e₁=eAxis 3:=by simp [L,e₁,c30rTod5GenuineMixedAngularInjection]
  have val(p q:Ω):chartB g (L b) (L p) (L q)=γ b p q:=by
    let dV(s:Ω):E:=mfderiv P3 STModel V (0,y) (0,mfderiv PC PC e.symm b s)
    calc
      _=H.g ((X∘K) (L b)) (mfderiv STModel STModel (X∘K) (L b) (L p))
          (mfderiv STModel STModel (X∘K) (L b) (L q)):=
        Tod3.Recovery.actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
          H.g (X∘K) (L b) (L p) (L q)
      _=H.g ((X∘K) (L b)) (dV p) (dV q):=
        congrArg₂ (fun u v:E=>H.g ((X∘K) (L b)) u v) (col p) (col q)
      _=H.g (V (0,y)) (dV p) (dV q):=congrArg (fun m:M=>H.g m (dV p) (dV q)) point
      _=γ b p q:=by
        change _=Xcap.γ (e.symm b) (mfderiv PC PC e.symm b p) (mfderiv PC PC e.symm b q)
        rw [γeq]
        rfl
  have v₂₂:f 2 2=γ b e₀ e₀:=by
    have h:=ft 0 0
    change f 2 2=g (actualNHReferenceRadialScaleCL 0 z) 2 2 at h
    rw [loc] at h
    exact h.trans ((chartB_axes g (L b) 2 2).symm.trans (by rw [←l₀];exact val e₀ e₀))
  have v₂₃:f 2 3=γ b e₀ e₁:=by
    have h:=ft 0 1
    change f 2 3=g (actualNHReferenceRadialScaleCL 0 z) 2 3 at h
    rw [loc] at h
    exact h.trans ((chartB_axes g (L b) 2 3).symm.trans (by rw [←l₀,←l₁];exact val e₀ e₁))
  have v₃₃:f 3 3=γ b e₁ e₁:=by
    have h:=ft 1 1
    change f 3 3=g (actualNHReferenceRadialScaleCL 0 z) 3 3 at h
    rw [loc] at h
    exact h.trans ((chartB_axes g (L b) 3 3).symm.trans (by rw [←l₁];exact val e₁ e₁))
  have sym:γ b e₁ e₀=γ b e₀ e₁:=
    (Xcap.positive (e.symm b)).2.1 (mfderiv PC PC e.symm b e₁) (mfderiv PC PC e.symm b e₀)
  change positiveGaussianCoframeFoot κ (f 2 2) (f 2 3) (f 3 3)=c30rTod5NormalizedMixedRindlerFourMatrix κ (γ b)
  rw [v₂₂,v₂₃,v₃₃]
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [positiveGaussianCoframeFoot,c30rTod5NormalizedMixedRindlerFourMatrix,sym,e₀,e₁]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_ordinary_gaussian_screen_reads_both_original_tangent_axes_of_its_measured_fixed_cap
