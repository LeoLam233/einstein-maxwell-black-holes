import C30RTod5TheActualEmptyAtInfinityGraphGetsItsCentralHessianFromTheSamePhysicalPressureOnEveryTrueAnnulusR3
import C30RTod5TheOriginalHarmonicADMTailPaysTheFourPhysicalRawCoefficientSlotsAndAUniformPositiveOpticalRadiusR3
import C30RTod5TheSameFinalPhysicalContactGraphPaysItsOwnWeakJetsInTheOriginalUnitHarmonicMarkR4

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.RestNewton
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4900000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

/-- The preliminary second price belongs to the height of the same
uncut physical section in its already-selected harmonic chart.
The height centering costs no derivatives and changes no pressure
or density current. -/
theorem c30rTod5_the_same_final_original_harmonic_height_has_one_limit_its_own_half_rate_Hessian_and_its_true_density_equation
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (u:Q→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let σ:=fun x=>f x/((1-f x)*Λ x)
    let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    ContMDiff CutModel RModel ∞ u→(∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ∃vInf:ℝ,let v:=fun x=>u (k.symm x)-vInf
      RestActualExteriorFirstJetRate v (1/2:ℝ) ∧
      ∃R≥1,∃A≥0,∀x:SpaceModel,R<‖x‖→ContDiffAt ℝ ∞ v x ∧
        (∀i j,|graphCoreHessian v x i j|≤A*‖x‖^(-(5/2):ℝ)) ∧
        0<1-actualOuterNativePressureNormSquare (γ x) (Λ x) (σ x) (θ x)
          (fun j=>normCutSpatialPartial v x j) ∧
        actualSpatialCoordinateDivergence (fun y i=>actualOuterNativePressureRow (γ y) (Λ y)
          (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro C Z ψ U f d Λ σ γ θ us law
  let v₀:=u∘k.symm
  obtain ⟨vInf,first⟩:=
    c30rTod5_the_actual_final_zero_contact_section_has_its_one_height_limit_and_true_unscaled_half_order_first_jet_on_the_same_harmonic_chart
      N Qe unit mp qa qb qψ k e b AF u us law
  obtain ⟨R,R1,κ,kp,g,a,ss,t,ft⟩:=
    c30rTod5_the_same_unscaled_adm_fields_pay_their_true_four_weighted_annular_coefficients_and_positive_floors N mp
  obtain ⟨S,S1,vs,pde⟩:=
    c30rTod5_the_same_physical_uncut_zero_graph_satisfies_the_exact_stationary_density_equation_in_its_original_unit_harmonic_chart
      N Qe unit mp qa qb qψ k e b AF u gap us law
  let T:=max R S
  have T1:1≤T:=R1.trans (le_max_left _ _)
  have tR:restActualExteriorOpen T⊆restActualExteriorOpen R:=by
    intro x hx
    change T<‖x‖ at hx
    change R<‖x‖
    exact (le_max_left R S).trans_lt hx
  have tS:restActualExteriorOpen T⊆restActualExteriorOpen S:=by
    intro x hx
    change T<‖x‖ at hx
    change S<‖x‖
    exact (le_max_right R S).trans_lt hx
  obtain ⟨F,F1,K,K0,H⟩:=
    c30rTod5_the_same_physical_density_equation_and_half_order_height_pay_its_own_two_written_derivatives
      γ Λ σ v₀ θ vInf T κ T1 kp (fun i j=>⟨((g i j).1).mono tR,(g i j).2⟩)
      (a.1.mono tR) a.2 (ss.1.mono tR) ss.2
      (fun i=>⟨((t i).1).mono tR,(t i).2⟩)
      (fun x hx=>let z:=ft x (tR hx);⟨z.1,z.2.1,z.2.2.1,z.2.2.2.2⟩)
      (fun x hx=>vs x (tS hx)) first (fun x hx=>pde x (tS hx))
  let v:=fun x=>v₀ x-vInf
  let O:=restActualExteriorOpen S
  have Oo:IsOpen O:=isOpen_lt continuous_const continuous_norm
  have deriv(x:SpaceModel)(hx:x∈O):fderiv ℝ v x=fderiv ℝ v₀ x:=
    ((vs x hx).differentiableAt (by simp)).hasFDerivAt.sub_const vInf |>.fderiv
  have germ(x:SpaceModel)(hx:x∈O):∀ᶠy in 𝓝 x,fderiv ℝ v y=fderiv ℝ v₀ y:=
    (show ∀ᶠy in 𝓝 x,y∈O from Oo.mem_nhds hx).mono (fun y hy=>deriv y hy)
  have HS(x:SpaceModel)(hx:x∈O)(i j:Ix3):graphCoreHessian v x i j=graphCoreHessian v₀ x i j:=by
    have h:graphDir (endUnitAxis j) v=ᶠ[𝓝 x] graphDir (endUnitAxis j) v₀:=
      (germ x hx).mono (fun y hy=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis j)) hy)
    exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) h.fderiv_eq
  refine ⟨vInf,first,max F S,F1.trans (le_max_left _ _),K,K0,fun x hx=>?_⟩
  have fx:F<‖x‖:=(le_max_left _ _).trans_lt hx
  have sx:x∈O:=(le_max_right _ _).trans_lt hx
  have real:=pde x sx
  have S₀:(fun j=>normCutSpatialPartial v x j)=(fun j=>normCutSpatialPartial v₀ x j):=
    funext (fun j=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis j)) (deriv x sx))
  refine ⟨(vs x sx).sub contDiffAt_const,fun i j=>(congrArg abs (HS x sx i j)).trans_le (H x fx i j),?_,?_⟩
  · change 0<1-actualOuterNativePressureNormSquare (γ x) (Λ x) (σ x) (θ x)
      (fun j=>normCutSpatialPartial v x j)
    exact (congrArg (fun p:Ix3→ℝ=>0<1-actualOuterNativePressureNormSquare
      (γ x) (Λ x) (σ x) (θ x) p) S₀).mpr real.1
  · change ∑i:Ix3,normCutSpatialPartial (fun y=>actualOuterNativePressureRow (γ y) (Λ y)
      (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i) x i=0
    have pulse(i:Ix3):(fun y=>actualOuterNativePressureRow (γ y) (Λ y)
        (σ y) (θ y) (fun j=>normCutSpatialPartial v y j) i)=ᶠ[𝓝 x]
      (fun y=>actualOuterNativePressureRow (γ y) (Λ y)
        (σ y) (θ y) (fun j=>normCutSpatialPartial v₀ y j) i):=
      (germ x sx).mono (fun y hy=>congrArg (fun L:SpaceModel→L[ℝ]ℝ=>
        actualOuterNativePressureRow (γ y) (Λ y) (σ y) (θ y) (fun j=>L (endUnitAxis j)) i) hy)
    calc
      _ = ∑i:Ix3,normCutSpatialPartial (fun y=>actualOuterNativePressureRow (γ y) (Λ y)
        (σ y) (θ y) (fun j=>normCutSpatialPartial v₀ y j) i) x i:=by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) (pulse i).fderiv_eq
      _=0:=real.2

#print axioms c30rTod5_the_same_final_original_harmonic_height_has_one_limit_its_own_half_rate_Hessian_and_its_true_density_equation
end
end EMClassification.Tod4

