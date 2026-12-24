import integration_tod3.RestActualCompactPhysicalDivergence
import integration_tod3.SpinActualCompactCollarPartition

/-! A scalar derivative contracted with a real vector is independent
of the chosen written chart of the same physical spatial section.
This is the geometric cancellation needed before summing compact
chart FTC contributions. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ContinuousLinearMap
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

structure RestActualSpatialDivergenceField {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) where
  vector : M→SpaceModel→SpaceModel
  smooth : ∀ p,ContDiffOn ℝ ∞ (vector p) (A.chart p).target
  changes : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    fderiv ℝ (A.transition p q) (A.chart p x) (vector p (A.chart p x))=vector q (A.chart q x)
  divergence : M→ℝ
  divContinuous : Continuous divergence
  actual_div : ∀ p y,y∈(A.chart p).target→
    (∑ i : Ix3,normCutSpatialPartial
      (fun z=>actualHorizontalChartDensity (A.metric p) z*vector p z i) y i)=
    actualHorizontalChartDensity (A.metric p) y*divergence ((A.chart p).symm y)

def restActualSpatialWrittenSmooth {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (φ : M→ℝ) : Prop :=
  ∀ p,ContDiffOn ℝ ∞ (φ ∘ (A.chart p).symm) (A.chart p).target

def RestActualSpatialDivergenceField.pairing
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (φ : M→ℝ) (x : M) : ℝ :=
  fderiv ℝ (φ ∘ (A.chart x).symm) (A.chart x x) (W.vector x (A.chart x x))

theorem RestActualSpatialDivergenceField.pairing_read_in_any_chart
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (φ : M→ℝ)
    (φs : restActualSpatialWrittenSmooth A φ) (p x : M) (hx : x∈(A.chart p).source) :
    W.pairing φ x=
      fderiv ℝ (φ ∘ (A.chart p).symm) (A.chart p x) (W.vector p (A.chart p x)) := by
  let e := A.chart p
  let q := A.chart x
  let f := A.transition p x
  let z := e x
  let t := q x
  have zT : z∈e.target := e.map_source hx
  have xS : x∈q.source := A.memSource x
  have tT : t∈q.target := q.map_source xS
  have z0 : e.symm z=x := e.left_inv hx
  have q0 : f z=t := A.transition_reads hx
  have C : ContinuousAt e.symm z := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zT)
  have D : Tendsto e.symm (𝓝 z) (𝓝 x) := by simpa only [z0] using C.tendsto
  have L : (φ ∘ e.symm)=ᶠ[𝓝 z] (φ ∘ q.symm) ∘ f :=
    (D.eventually (q.open_source.mem_nhds xS)).mono (fun y hy=>by
      change φ (e.symm y)=φ (q.symm (q (e.symm y)))
      rw [q.left_inv hy])
  have hF := (A.transitionDiff p x x ⟨hx,xS⟩).hasFDerivAt
  have hQ : DifferentiableAt ℝ (φ ∘ q.symm) (f z) := by
    rw [q0]
    exact (((φs x) t tT).contDiffAt (q.open_target.mem_nhds tT)).differentiableAt (by simp)
  have J := (hQ.hasFDerivAt.comp z hF).fderiv
  rw [←L.fderiv_eq] at J
  have P := congrArg (fun T : SpaceModel→L[ℝ]ℝ=>T (W.vector p z)) J
  change _=(fderiv ℝ (φ ∘ q.symm) (f z)) ((fderiv ℝ f z) (W.vector p z)) at P
  have Q := W.changes p x x ⟨hx,xS⟩
  change fderiv ℝ f z (W.vector p z)=W.vector x t at Q
  rw [q0,Q] at P
  exact P.symm

theorem RestActualSpatialDivergenceField.pairing_continuous
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (W : RestActualSpatialDivergenceField A) (φ : M→ℝ)
    (φs : restActualSpatialWrittenSmooth A φ) :
    Continuous (W.pairing φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := A.chart x
  let z := e x
  let a := φ ∘ e.symm
  have xS : x∈e.source := A.memSource x
  have zT : z∈e.target := e.map_source xS
  have dA : ContDiffOn ℝ ∞ (fderiv ℝ a) e.target := (φs x).fderiv_of_isOpen e.open_target (by simp)
  have P : ContinuousAt (fun y=>fderiv ℝ a y (W.vector x y)) z :=
    (((dA.clm_apply (W.smooth x)).continuousOn) z zT).continuousAt (e.open_target.mem_nhds zT)
  have E := P.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds xS))
  apply E.congr
  filter_upwards [e.open_source.mem_nhds xS] with y hy
  exact (W.pairing_read_in_any_chart φ φs x y hy).symm

theorem rest_mass_true_cutoff_density_product_divergence
    (ρ D : SpaceModel→ℝ) (J : SpaceModel→SpaceModel) (φ : SpaceModel→ℝ)
    (x : SpaceModel) (w : DifferentiableAt ℝ φ x)
    (G : ∀ i : Ix3,DifferentiableAt ℝ (fun y=>ρ y*J y i) x)
    (R : (∑ i : Ix3,normCutSpatialPartial (fun y=>ρ y*J y i) x i)=ρ x*D x) :
    (∑ i : Ix3,normCutSpatialPartial (fun y=>φ y*(ρ y*J y i)) x i)=
      ρ x*(φ x*D x+(fderiv ℝ φ x) (J x)) := by
  have E (i : Ix3) :
      normCutSpatialPartial (fun y=>φ y*(ρ y*J y i)) x i=
        φ x*normCutSpatialPartial (fun y=>ρ y*J y i) x i+
          normCutSpatialPartial φ x i*(ρ x*J x i) := by
    have Q := (w.hasFDerivAt.mul (G i).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>φ y*(ρ y*J y i)) x=_ at Q
    unfold normCutSpatialPartial
    rw [Q,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  simp_rw [E]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,R]
  have P (i : Ix3) : normCutSpatialPartial φ x i*(ρ x*J x i)=
      ρ x*(J x i*normCutSpatialPartial φ x i) := by ring
  simp_rw [P,←Finset.mul_sum]
  have D : (∑ i : Ix3,J x i*normCutSpatialPartial φ x i)=fderiv ℝ φ x (J x) := by
    conv_rhs => rw [←sum_smul_endUnitAxis (J x)]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [D]
  ring

#print axioms RestActualSpatialDivergenceField.pairing_read_in_any_chart
#print axioms RestActualSpatialDivergenceField.pairing_continuous
#print axioms rest_mass_true_cutoff_density_product_divergence
end
end EMClassification.Tod3.RestHarmonic
