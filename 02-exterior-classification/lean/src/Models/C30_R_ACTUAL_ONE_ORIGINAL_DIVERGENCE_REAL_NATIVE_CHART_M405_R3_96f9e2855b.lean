import integration_tod3.RestActualSpatialDivergencePairing
import integration_tod3.RecoveryActualConformalFlux

/-! Transport one genuine intrinsic gradient using the actual spatial
Gram and vector transformation of the very same atlas. The calculation
uses only the smooth chart change, not an independent inverse bound on
its derivative. The divergence identity then pays the written Laplacian
on every physical chart, not just at its distinguished center. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_actual_the_same_original_gradient_at_each_of_its_own_physical_centers_is_the_true_written_gradient_at_every_point_of_every_native_chart
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (u : M→ℝ) (smooth : restActualSpatialWrittenSmooth A u)
    (V : RestActualSpatialDivergenceField A)
    (center : ∀ q,(V.vector q (A.chart q q)).ofLp =
      actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) (A.chart q q)) :
    ∀ p y,y∈(A.chart p).target→
      (V.vector p y).ofLp=actualRecoveryGradient (A.metric p) (u∘(A.chart p).symm) y := by
  intro p y hy
  let e := A.chart p
  let x := e.symm y
  let q := A.chart x
  let t := q x
  let F := A.transition p x
  let L := fderiv ℝ F y
  let J := actualSpatialTransferMatrix L
  let f := u∘e.symm
  let g := u∘q.symm
  let h₀ := A.metric p y
  let h₁ := A.metric x t
  let v₀ := V.vector p y
  let v₁ := V.vector x t
  let d₀ := fun i:Ix3=>fderiv ℝ f y (endUnitAxis i)
  let d₁ := fun i:Ix3=>fderiv ℝ g t (endUnitAxis i)
  have xS : x∈e.source := e.map_target hy
  have xQ : x∈q.source := A.memSource x
  have ty : t∈q.target := q.map_source xQ
  have ey : e x=y := e.right_inv hy
  have fy : F y=t := (congrArg F ey).symm.trans (A.transition_reads xS)
  have diffF : DifferentiableAt ℝ F y := by
    rw [←ey]
    exact A.transitionDiff p x x ⟨xS,xQ⟩
  have diffg : DifferentiableAt ℝ g t :=
    ((smooth x t ty).contDiffAt (q.open_target.mem_nhds ty)).differentiableAt (by simp)
  have clos : ContinuousAt e.symm y := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hy)
  have near : f=ᶠ[𝓝 y]g∘F :=
    (clos.eventually (q.open_source.mem_nhds xQ)).mono (fun z hz=>by
      change u (e.symm z)=u (q.symm (q (e.symm z)))
      rw [q.left_inv hz])
  have dC : fderiv ℝ f y = (fderiv ℝ g t).comp L := by
    have dG : DifferentiableAt ℝ g (F y) := fy.symm ▸ diffg
    rw [near.fderiv_eq,fderiv_comp y dG diffF,fy]
  have transGrad : d₀ = J.transpose.mulVec d₁ := by
    funext i
    have eq := congrArg (fun S : SpaceModel→L[ℝ]ℝ=>S (endUnitAxis i)) dC
    change d₀ i=fderiv ℝ g t (L (endUnitAxis i)) at eq
    rw [←sum_smul_endUnitAxis (L (endUnitAxis i)),map_sum] at eq
    simp only [map_smul,smul_eq_mul] at eq
    change d₀ i = ∑ j : Ix3,J j i*d₁ j
    simpa only [J,d₁,actual_spatial_transfer_axis] using eq
  have ge : h₀=J.transpose*h₁*J := by
    have h := A.metricTransition p x x ⟨xS,xQ⟩
    rw [ey] at h
    change h₀=J.transpose*A.metric x (F y)*J at h
    rw [fy] at h
    exact h
  have ve : L v₀=v₁ := by
    have h := V.changes p x x ⟨xS,xQ⟩
    rw [ey] at h
    exact h
  have representation : J.mulVec v₀.ofLp=v₁.ofLp :=
    (actual_spatial_transfer_vector L v₀).trans
      (congrArg WithLp.ofLp ve)
  have norm₁ : h₁.mulVec v₁.ofLp=d₁ := by
    have c : v₁.ofLp=(h₁⁻¹).mulVec d₁ := center x
    rw [c,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv h₁ (isUnit_iff_ne_zero.mpr (A.metricPositive x t ty).ne'),Matrix.one_mulVec]
  have n₀ : h₀.mulVec v₀.ofLp=d₀ := by
    calc
      _=((J.transpose*h₁)*J).mulVec v₀.ofLp := congrArg (fun A:SpinRealMatrix=>A.mulVec v₀.ofLp) ge
      _=J.transpose.mulVec (h₁.mulVec (J.mulVec v₀.ofLp)) := by simp only [Matrix.mulVec_mulVec,mul_assoc]
      _=J.transpose.mulVec d₁ := by rw [representation,norm₁]
      _=_ := transGrad.symm
  have ok : IsUnit h₀.det := isUnit_iff_ne_zero.mpr (A.metricPositive p y hy).ne'
  change v₀.ofLp=h₀⁻¹.mulVec d₀
  calc
    _=(h₀⁻¹*h₀).mulVec v₀.ofLp := by rw [Matrix.nonsing_inv_mul h₀ ok,Matrix.one_mulVec]
    _=h₀⁻¹.mulVec (h₀.mulVec v₀.ofLp) := by rw [Matrix.mulVec_mulVec]
    _=_ := congrArg (fun a:Tangent=>h₀⁻¹.mulVec a) n₀

theorem kn_actual_zero_intrinsic_divergence_of_the_same_original_gradient_field_pays_the_written_density_harmonic_equation_on_every_true_native_chart
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (u : M→ℝ) (smooth : restActualSpatialWrittenSmooth A u)
    (V : RestActualSpatialDivergenceField A)
    (center : ∀ q,(V.vector q (A.chart q q)).ofLp =
      actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) (A.chart q q))
    (div : ∀ q,V.divergence q=0) :
    ∀ p y,y∈(A.chart p).target→
      actualRecoveryDensityLaplace (A.metric p) (u∘(A.chart p).symm) y=0 := by
  intro p y hy
  let h := A.metric p
  let u₀ := u∘(A.chart p).symm
  have eq := kn_actual_the_same_original_gradient_at_each_of_its_own_physical_centers_is_the_true_written_gradient_at_every_point_of_every_native_chart A u smooth V center p
  have near (i:Ix3) :
      (fun z=>actualHorizontalChartDensity h z*V.vector p z i)=ᶠ[𝓝 y]
        (fun z=>actualHorizontalChartDensity h z*actualRecoveryGradient h u₀ z i) :=
    ((A.chart p).open_target.eventually_mem hy).mono (fun z hz=>
      congrArg (fun w:Tangent=>actualHorizontalChartDensity h z*w i) (eq z hz))
  have source := V.actual_div p y hy
  rw [div ((A.chart p).symm y),mul_zero] at source
  calc
    actualRecoveryDensityLaplace h u₀ y=
        ∑ i : Ix3,normCutSpatialPartial (fun z=>actualHorizontalChartDensity h z*V.vector p z i) y i := by
      unfold actualRecoveryDensityLaplace
      apply Finset.sum_congr rfl
      intro i _
      have ax : horizontalSpatialAxis i=endUnitAxis i := by
        ext j
        change (if j=i then (1:ℝ) else 0)=(if i=j then (1:ℝ) else 0)
        by_cases e : i=j
        · subst j
          simp
        · simp [e,Ne.symm e]
      simp only [normCutSpatialPartial,←ax]
      exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (horizontalSpatialAxis i)) (near i).fderiv_eq.symm
    _=0 := source

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_zero_intrinsic_divergence_of_the_same_original_gradient_field_pays_the_written_density_harmonic_equation_on_every_true_native_chart
