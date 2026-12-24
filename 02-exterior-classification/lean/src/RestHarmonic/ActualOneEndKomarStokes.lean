import integration_tod3.RestActualSpatialEndCutoffFlux
import integration_tod3.PairedFluxActualIntrinsicAtlas

/-! True one-ended cutoff production. Its compact support follows
from the actual compact core of a section with no inner ends,
and its smoothness at the outer-chart edge from the closed
farther radial subend. No boundary condition on the field is
inserted at that edge. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_actual_exterior_one_end_has_true_compact_radial_cutoff
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (A : ActualSpatialMetricAtlas M) (p : M)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (a b : ℝ) (a0 : 0<a) (ab : a<b)
    (closedTail : IsClosed {x : M | x∈(A.chart p).source ∧ a≤‖A.chart p x‖})
    (compactCore : IsCompact {x : M | ¬ (x∈(A.chart p).source ∧ b<‖A.chart p x‖)}) :
    ∃ φ : M→ℝ,restActualSpatialWrittenSmooth A φ ∧ HasCompactSupport φ ∧
      (∀ y∈(A.chart p).target,(φ ∘ (A.chart p).symm)=ᶠ[𝓝 y]
        (fun z=>1-restActualExteriorRadialTest a b z)) ∧
      ∀ x∉(A.chart p).source,φ=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
  classical
  let e := A.chart p
  let χ := restActualExteriorRadialTest a b
  let φ := fun x : M=>if x∈e.source then 1-χ (e x) else 1
  have χC : ContDiff ℝ ∞ χ := actual_MP_distance_rise_smooth 0 a b a0 ab
  have χ0 (y : SpaceModel) (hy : ‖y‖≤a) : χ y=0 := by
    change actualMPRadialRise a b ‖y-0‖=0
    rw [sub_zero]
    exact actual_MP_rise_zero a b _ ab hy
  have χ1 (y : SpaceModel) (hy : b≤‖y‖) : χ y=1 := by
    change actualMPRadialRise a b ‖y-0‖=1
    rw [sub_zero]
    exact actual_MP_rise_one a b _ ab hy
  have φOutside (x : M) (hx : x∉e.source) : φ=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
    have O : ∀ᶠ y in 𝓝 x,¬ (y∈e.source ∧ a≤‖e y‖) :=
      closedTail.isOpen_compl.mem_nhds (fun h=>hx h.1)
    filter_upwards [O] with y hy
    by_cases ys : y∈e.source
    · have r := (not_le.mp (fun h=>hy ⟨ys,h⟩)).le
      rw [show φ y=1-χ (e y) from ite_eq_left ys,χ0 _ r,sub_zero]
    · exact ite_eq_right ys
  have φK : HasCompactSupport φ := by
    apply compactCore.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ compactCore.isClosed
    intro x hx
    by_contra no
    change ¬¬(x∈e.source ∧ b<‖e x‖) at no
    have yes := not_not.mp no
    exact hx (by
      rw [show φ x=1-χ (e x) from ite_eq_left yes.1,χ1 _ yes.2.le,sub_self])
  have φS : restActualSpatialWrittenSmooth A φ := by
    intro q y hy
    let f := A.chart q
    let x := f.symm y
    have xs : x∈f.source := f.map_target hy
    have xy : f x=y := f.right_inv hy
    by_cases xp : x∈e.source
    · have T := smooth q x ⟨xs,xp⟩
      rw [xy] at T
      have D : ContDiffAt ℝ ∞ (fun z=>1-χ (A.transition q p z)) y :=
        contDiffAt_const.sub (χC.contDiffAt.comp y T)
      have E := actual_spatialAtlas_local_written_overlap A q p x ⟨xs,xp⟩
      rw [xy] at E
      have R : (φ ∘ f.symm)=ᶠ[𝓝 y](fun z=>1-χ (A.transition q p z)) := E.mono (fun z hz=>by
        change φ (f.symm z)=1-χ (e (f.symm z))
        exact ite_eq_left hz.2.2)
      exact (D.congr_of_eventuallyEq R).contDiffWithinAt
    · have D : Tendsto f.symm (𝓝 y) (𝓝 x) :=
        (f.symm.continuousOn.continuousAt (f.open_target.mem_nhds hy)).tendsto
      have E : (φ ∘ f.symm)=ᶠ[𝓝 y](fun _=>(1:ℝ)) := (φOutside x xp).comp_tendsto D
      exact (contDiffAt_const.congr_of_eventuallyEq E).contDiffWithinAt
  refine ⟨φ,φS,φK,?_,φOutside⟩
  intro y hy
  have T : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
  exact T.mono (fun z hz=>by
    change φ (e.symm z)=1-χ z
    rw [show φ (e.symm z)=1-χ (e (e.symm z)) from ite_eq_left (e.map_target hz), e.right_inv hz])

theorem rest_actual_true_closed_current_no_inner_ends_zero_outer_flux
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M] [T2Space M] [NormalSpace M]
    [SigmaCompactSpace M] [LocallyCompactSpace M] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    {A : ActualSpatialMetricAtlas M} (W : RestActualSpatialDivergenceField A)
    (p : M) (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (compatible : ∀ f : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ f → restActualSpatialWrittenSmooth A f)
    (R r : ℝ) (rR : R<r) (r0 : 0<r) (J : Ix3→SpaceModel→ℝ)
    (Jc : ∀ i,ContinuousOn (J i) (restActualExteriorOpen R))
    (endChart : restActualExteriorOpen R⊆(A.chart p).target)
    (closedTail : IsClosed {x : M | x∈(A.chart p).source ∧ r≤‖A.chart p x‖})
    (compactCore : ∀ b,r<b→IsCompact {x : M | ¬ (x∈(A.chart p).source ∧ b<‖A.chart p x‖)})
    (native : ∀ y∈(A.chart p).target,∀ i,J i y=
      actualHorizontalChartDensity (A.metric p) y*W.vector p y i)
    (closed : ∀ x,W.divergence x=0) :
    restActualExteriorAngularFlux J r=0 := by
  apply rest_actual_zero_thin_shell_means_force_true_sphere_zero R r rR r0 J Jc
  intro n
  let b := r+((n:ℝ)+2)⁻¹
  have rb : r<b := lt_add_of_pos_right _ (by positivity)
  obtain ⟨φ,φS,φK,G,off⟩ := rest_actual_exterior_one_end_has_true_compact_radial_cutoff A p smooth
    r b r0 rb closedTail (compactCore b rb)
  have L := W.native_global_compact_test compatible φ φS φK
  simp only [closed,mul_zero,zero_add] at L
  have shell : restActualExteriorAnnulus r b⊆(A.chart p).target :=
    fun y hy=>endChart (rR.trans_le hy.1)
  have T := rest_actual_native_end_cutoff_pairing_reads_same_shell W p φ φS R r b rR r0 rb J Jc
    shell native G (fun x hx=>by
      let e := A.chart x
      have xs := A.memSource x
      have qD : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        have P := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source xs))).tendsto
        rw [e.left_inv xs] at P
        exact P
      have H : (φ ∘ e.symm)=ᶠ[𝓝 (e x)](fun _=>(1:ℝ)) := (off x hx).comp_tendsto qD
      unfold RestActualSpatialDivergenceField.pairing
      rw [H.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) (e x)).fderiv]
      rfl)
  rw [L] at T
  exact neg_eq_zero.mp T.symm

#print axioms rest_actual_exterior_one_end_has_true_compact_radial_cutoff
#print axioms rest_actual_true_closed_current_no_inner_ends_zero_outer_flux
end
end EMClassification.Tod3.RestHarmonic
