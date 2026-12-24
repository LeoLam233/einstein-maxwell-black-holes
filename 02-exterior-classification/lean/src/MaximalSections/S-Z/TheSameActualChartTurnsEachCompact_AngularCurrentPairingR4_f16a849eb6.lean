import C30RTod5TheCompactActualAngularAdjointTestTransposesItsGenuineLocalDriftWithoutExtendingTheTrialAcrossABadChartBoundaryR3
import C30RTod5ALiteralOriginalAngularAreaChartTransportsItsWholeCompactPhysicalIntegralToTheTrueWrittenDensityR2

namespace EMClassification.Tod4
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "E₂" => LabelPlane
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

variable {Y:Type*}[TopologicalSpace Y][T2Space Y][MeasurableSpace Y][BorelSpace Y][ChartedSpace (ℝ×ℝ) Y]

/-- On the physical surface, the adjoint coefficient test is divided by
its exact original area density. The transpose once again gives that
density in the flux pairing of the same actual chart. -/
theorem c30rTod5_the_same_actual_angular_adjoint_test_returns_the_negative_physical_current_in_the_original_area
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)
    (read:∀i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source)
    (i:Y)(δ:∀z∈(B.chart i).target,0<B.realDensity i z)
    (O:Set E₂)(oo:IsOpen O)(Ot:O⊆(B.chart i).target)
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)(as:∀k l,ContDiff ℝ ∞ (a k l))(bs:∀k,ContDiff ℝ ∞ (b k))
    (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆O)
    (u:Y→ℝ)(uc:Continuous u)(g:E₂→ℝ)(gS:ContDiff ℝ ∞ g)(gu:EqOn g (u∘(B.chart i).symm) O)
    (X:∀x:Y,TangentSpace I₂ x)
    (originalC:Continuous (fun x=>(show ℝ from mfderiv I₂ I₁ (c30rTod5ActualGlobalCompactAngularTest (B.chart i) p) x (X x))))
    (physical:∀z∈O,
      let v:=u∘(B.chart i).symm
      B.realDensity i z*(show ℝ from mfderiv I₂ I₁ (c30rTod5ActualGlobalCompactAngularTest (B.chart i) p)
          ((B.chart i).symm z) (X ((B.chart i).symm z)))=
        (∑ k,∑ l,∂₀ k v z*(a k l z*∂₀ l p z))+∑k,∂₀ k p z*(b k z*v z)) :
    (∫x,u x*(c30rTod5ActualCompactAngularAreaTest B i (c30rTod5EuclideanAngularWeakOperator a b p)) x ∂μ)=
      -(∫x,(show ℝ from mfderiv I₂ I₁ (c30rTod5ActualGlobalCompactAngularTest (B.chart i) p) x (X x)) ∂μ) := by
  classical
  let e:=B.chart i
  let D:=c30rTod5EuclideanAngularWeakOperator a b p
  let q:=c30rTod5ActualCompactAngularAreaTest B i D
  let W:=fun x=>(show ℝ from mfderiv I₂ I₁ (c30rTod5ActualGlobalCompactAngularTest e p) x (X x))
  have D' :=c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test a b as bs p ps
  have Dk:HasCompactSupport D:=pk.of_isClosed_subset isClosed_closure D'.2
  have qC:Continuous q:=
    (c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
      B i (0:Measure Y) δ D D'.1.continuous Dk (D'.2.trans (pt.trans Ot))).1
  have left := c30rTod5_the_exact_original_area_of_one_true_chart_transports_every_supported_physical_integral
    B μ read i δ (fun x=>u x*q x) (uc.mul qC).measurable (fun x X=>by
      change u x*(e.source.indicator (fun x=>D (e x)/B.realDensity i (e x)) x)=0
      rw [indicator_of_notMem X,mul_zero])
  have fsub:tsupport (c30rTod5ActualGlobalCompactAngularTest e p)⊆e.symm '' tsupport p:=by
    let K:=e.symm '' tsupport p
    have kc:IsCompact K:=pk.image_of_continuousOn (e.continuousOn_symm.mono (pt.trans Ot))
    apply closure_minimal _ kc.isClosed
    intro x hx
    by_contra h
    apply hx
    by_cases H:x∈e.source
    · have zz:e x∉tsupport p:=fun hy=>h ⟨e x,hy,e.left_inv H⟩
      simp [c30rTod5ActualGlobalCompactAngularTest,indicator_of_mem H,image_eq_zero_of_notMem_tsupport zz]
    · exact indicator_of_notMem H _
  have off(x:Y)(off:x∉e.symm '' tsupport p):W x=0:=
    c30rTod5_the_actual_manifold_test_differential_is_zero_away_from_its_true_physical_support _ x
      (fun h=>off (fsub h)) (X x)
  have right := c30rTod5_the_exact_original_area_of_one_true_chart_transports_every_supported_physical_integral
    B μ read i δ W originalC.measurable (fun x nx=>off x (fun h=>by
      rcases h with ⟨z,zs,he⟩
      exact nx (he ▸ e.map_target (Ot (pt zs)))))
  have leftEq:(∫ x,u x*q x ∂μ)=∫ z in O,D z*(u∘e.symm) z:=by
    rw [left]
    have fit:O.indicator (fun z=>D z*(u∘e.symm) z)=
        e.target.indicator (fun z=>B.realDensity i z*(u (e.symm z)*q (e.symm z))):=by
      funext z
      by_cases Z:z∈e.target
      · rw [indicator_of_mem Z]
        have W₀:q (e.symm z)=D z/B.realDensity i z:=by
          change e.source.indicator (fun x=>D (e x)/B.realDensity i (e x)) (e.symm z)=_
          rw [indicator_of_mem (e.map_target Z),e.right_inv Z]
        rw [W₀]
        have eq:B.realDensity i z*(u (e.symm z)*(D z/B.realDensity i z))=D z*(u∘e.symm) z:=by
          change _=D z*u (e.symm z)
          field_simp [(δ z Z).ne'] <;> ring
        rw [eq]
        by_cases o:z∈O
        · exact indicator_of_mem o _
        · have dz:D z=0:=image_eq_zero_of_notMem_tsupport (fun h=>o (pt (D'.2 h)))
          rw [indicator_of_notMem o,dz,zero_mul]
      · rw [indicator_of_notMem Z,indicator_of_notMem (fun h=>Z (Ot h))]
    rw [←integral_indicator e.open_target.measurableSet,←integral_indicator oo.measurableSet,fit]
  let J:=fun z=>(∑k:Fin 2,∑l:Fin 2,∂₀ k (u∘e.symm) z*(a k l z*∂₀ l p z))+
    ∑ k:Fin 2,∂₀ k p z*(b k z*(u∘e.symm) z)
  have rightEq:(∫x,W x ∂μ)=∫ z in O,J z:=by
    rw [right]
    have eq:O.indicator J=e.target.indicator (fun z=>B.realDensity i z*W (e.symm z)):=by
      funext z
      by_cases Z:z∈e.target
      · rw [indicator_of_mem Z]
        by_cases R:z∈O
        · rw [indicator_of_mem R]
          exact (physical z R).symm
        · have x:e.symm z∉e.symm '' tsupport p:=by
            rintro ⟨w,wp,eq⟩
            have wZ:w∈e.target:=Ot (pt wp)
            have f:=congrArg (fun x=>e x) eq
            rw [e.right_inv Z,e.right_inv wZ] at f
            exact R (f ▸ pt wp)
          rw [indicator_of_notMem R,off _ x,mul_zero]
      · rw [indicator_of_notMem Z,indicator_of_notMem (fun h=>Z (Ot h))]
    rw [←integral_indicator e.open_target.measurableSet,←integral_indicator oo.measurableSet,eq]
  change (∫x,u x*q x ∂μ)= -(∫x,W x ∂μ)
  rw [leftEq,rightEq]
  exact c30rTod5_the_same_written_adjoint_test_transposes_the_original_local_gradient_and_drift_on_its_actual_compact_support
    a b as bs O oo (u∘e.symm) g p gS gu ps pk pt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_angular_adjoint_test_returns_the_negative_physical_current_in_the_original_area