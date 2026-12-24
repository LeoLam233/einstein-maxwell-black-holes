import integration_tod3.RestActualSpatialGlobalCompactStokes

/-! Extend one genuine chart-local current by zero across a target
chart boundary. Smoothness is only required where the original
target chart exists. Compact support strictly inside that open
preimage separates every boundary point from the current. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix MeasureTheory TopologicalSpace
open Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

def actualOriginalLocalProjectionChartDomain {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (O : Set M) (p : M) : Set SpaceModel :=
  (A.chart p).target ∩ (A.chart p).symm ⁻¹' O

theorem actualOriginalLocalProjectionChartDomain_open {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (O : Set M) (Oo : IsOpen O) (p : M) :
    IsOpen (actualOriginalLocalProjectionChartDomain A O p) := by
  let e := A.chart p
  exact e.symm.continuousOn.isOpen_inter_preimage e.open_target Oo

theorem actualOriginalLocalPiola_zero_extend_by_support_in_open_source
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (A : ActualSpatialMetricAtlas M) (O K : Set M) (Oo : IsOpen O)
    (Kc : IsCompact K) (KO : K⊆O) (V : M→SpaceModel→SpaceModel) (D : M→ℝ)
    (Vs : ∀ p,ContDiffOn ℝ ∞ (V p) (actualOriginalLocalProjectionChartDomain A O p))
    (Vt : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→x∈O→
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x))
    (Ds : ContinuousOn D O)
    (read : ∀ p y,y∈actualOriginalLocalProjectionChartDomain A O p→
      (∑ i : Ix3,normCutSpatialPartial
        (fun z=>actualHorizontalChartDensity (A.metric p) z*V p z i) y i)=
      actualHorizontalChartDensity (A.metric p) y*D ((A.chart p).symm y))
    (offV : ∀ p y,y∈actualOriginalLocalProjectionChartDomain A O p→
      (A.chart p).symm y∉K→V p y=0)
    (offD : ∀ x∈O,x∉K→D x=0) :
    ∃ E : RestActualSpatialDivergenceField A,
      (∀ x∈O,E.divergence x=D x) ∧
      (∀ x∉K,E.divergence x=0 ∧ E.vector x (A.chart x x)=0) := by
  classical
  let J := fun p y=>if (A.chart p).symm y∈O then V p y else 0
  let B := O.indicator D
  have inside (p : M) (y : SpaceModel) (Y : y∈actualOriginalLocalProjectionChartDomain A O p) :
      J p=ᶠ[𝓝 y] V p :=
    ((actualOriginalLocalProjectionChartDomain_open A O Oo p).eventually_mem Y).mono
      (fun _ Z=>ite_eq_left Z.2)
  have outside (p : M) (y : SpaceModel) (Y : y∈(A.chart p).target)
      (X : (A.chart p).symm y∉K) : J p=ᶠ[𝓝 y] 0 := by
    let e := A.chart p
    have E := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds Y)).tendsto
    filter_upwards [E.eventually (Kc.isClosed.isOpen_compl.eventually_mem X),
      e.open_target.eventually_mem Y] with z Z Zt
    by_cases O' : e.symm z∈O
    · exact (ite_eq_left O').trans (offV p z ⟨Zt,O'⟩ Z)
    · exact ite_eq_right O'
  have bOut (x : M) (X : x∉K) : B=ᶠ[𝓝 x] 0 := by
    filter_upwards [Kc.isClosed.isOpen_compl.eventually_mem X] with y Y
    by_cases O' : y∈O
    · exact (indicator_of_mem O' D).trans (offD y O' Y)
    · exact indicator_of_notMem O' D
  let W : RestActualSpatialDivergenceField A :=
    { vector:=J
      smooth:=by
        intro p y Y
        by_cases X : (A.chart p).symm y∈O
        · have Z : y∈actualOriginalLocalProjectionChartDomain A O p := ⟨Y,X⟩
          have S := (Vs p y Z).contDiffAt
            ((actualOriginalLocalProjectionChartDomain_open A O Oo p).mem_nhds Z)
          exact (S.congr_of_eventuallyEq (inside p y Z)).contDiffWithinAt
        · have Z : (A.chart p).symm y∉K := fun H=>X (KO H)
          exact (contDiffAt_const.congr_of_eventuallyEq (outside p y Y Z)).contDiffWithinAt
      changes:=by
        intro p q x X
        by_cases H : x∈O
        · simp only [J,(A.chart p).left_inv X.1,(A.chart q).left_inv X.2,ite_eq_left H]
          exact Vt p q x X H
        · simp only [J,(A.chart p).left_inv X.1,(A.chart q).left_inv X.2,ite_eq_right H,map_zero]
      divergence:=B
      divContinuous:=by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases H : x∈O
        · exact (Ds.continuousAt (Oo.mem_nhds H)).congr
            ((Oo.eventually_mem H).mono (fun _ Y=>(indicator_of_mem Y D).symm))
        · exact continuousAt_const.congr (bOut x (fun N=>H (KO N))).symm
      actual_div:=by
        intro p y Y
        let e := A.chart p
        by_cases H : e.symm y∈O
        · change _ = actualHorizontalChartDensity (A.metric p) y*B (e.symm y)
          rw [show B (e.symm y)=D (e.symm y) from indicator_of_mem H _]
          rw [←read p y ⟨Y,H⟩]
          apply Finset.sum_congr rfl
          intro i _
          unfold normCutSpatialPartial
          have Eq : (fun z=>actualHorizontalChartDensity (A.metric p) z*J p z i)
              =ᶠ[𝓝 y] (fun z=>actualHorizontalChartDensity (A.metric p) z*V p z i) :=
            (inside p y ⟨Y,H⟩).mono (fun z E=>congrArg (fun a : SpaceModel=>actualHorizontalChartDensity (A.metric p) z*a i) E)
          rw [Eq.fderiv_eq]
        · change _ = actualHorizontalChartDensity (A.metric p) y*B (e.symm y)
          rw [show B (e.symm y)=0 from indicator_of_notMem H _,mul_zero]
          apply Finset.sum_eq_zero
          intro i _
          unfold normCutSpatialPartial
          have Eq : (fun z=>actualHorizontalChartDensity (A.metric p) z*J p z i)
              =ᶠ[𝓝 y] (fun _=>(0:ℝ)) :=
            (outside p y Y (fun Z=>H (KO Z))).mono (fun z E=>by change actualHorizontalChartDensity (A.metric p) z*J p z i=0; rw [E]; simp)
          rw [Eq.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv]
          rfl }
  refine ⟨W,fun x X=>indicator_of_mem X D,?_⟩
  intro x X
  have xS := A.memSource x
  have xT := (A.chart x).map_source xS
  refine ⟨(bOut x X).eq_of_nhds,(outside x _ xT (by rwa [(A.chart x).left_inv xS])).eq_of_nhds⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalLocalProjectionChartDomain_open
#print axioms EMClassification.Tod4.actualOriginalLocalPiola_zero_extend_by_support_in_open_source
