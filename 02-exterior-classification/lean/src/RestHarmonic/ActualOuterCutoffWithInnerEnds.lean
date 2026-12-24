import integration_tod3.RestActualSpatialEndCutoffFlux
import integration_tod3.PairedFluxActualIntrinsicAtlas

/-! The true outer cutoff is smooth whether or not there are
inner ends. Compactness is required only for the derivative shell
and, later, for the finite product of all selected cutoffs. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_actual_outer_radial_cutoff_without_excluding_inner_ends
    {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (p : M)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (a b : ℝ) (a0 : 0<a) (ab : a<b)
    (closedTail : IsClosed {x : M | x∈(A.chart p).source ∧ a≤‖A.chart p x‖}) :
    ∃ φ : M→ℝ,restActualSpatialWrittenSmooth A φ ∧ (∀ x,0≤φ x ∧ φ x≤1) ∧
      (∀ y∈(A.chart p).target,(φ ∘ (A.chart p).symm)=ᶠ[𝓝 y]
        (fun z=>1-restActualExteriorRadialTest a b z)) ∧
      (∀ x∉{y : M | y∈(A.chart p).source ∧ a≤‖A.chart p y‖},φ=ᶠ[𝓝 x](fun _=>(1:ℝ))) ∧
      ∀ x∈(A.chart p).source,b≤‖A.chart p x‖→φ x=0 := by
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
  have φOutside (x : M) (hx : x∉{y : M | y∈e.source ∧ a≤‖e y‖}) : φ=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by
    have O : ∀ᶠ y in 𝓝 x,¬ (y∈e.source ∧ a≤‖e y‖) :=
      closedTail.isOpen_compl.mem_nhds hx
    filter_upwards [O] with y hy
    by_cases ys : y∈e.source
    · have r := (not_le.mp (fun h=>hy ⟨ys,h⟩)).le
      rw [show φ y=1-χ (e y) from ite_eq_left ys,χ0 _ r,sub_zero]
    · exact ite_eq_right ys
  have φRange (x : M) : 0≤φ x ∧ φ x≤1 := by
    by_cases hx : x∈e.source
    · rw [show φ x=1-χ (e x) from ite_eq_left hx]
      let r := ‖e x‖
      have L := actual_MP_rise_mono a b ab (min_le_right a r)
      have H := actual_MP_rise_mono a b ab (le_max_right b r)
      rw [actual_MP_rise_zero a b _ ab (min_le_left a r)] at L
      rw [actual_MP_rise_one a b _ ab (le_max_left b r)] at H
      change 0≤1-actualMPRadialRise a b ‖e x-(0:SpaceModel)‖ ∧ 1-actualMPRadialRise a b ‖e x-(0:SpaceModel)‖≤1
      rw [sub_zero]
      exact ⟨sub_nonneg.mpr H,sub_le_self _ L⟩
    · rw [show φ x=1 from ite_eq_right hx]
      exact ⟨zero_le_one,le_rfl⟩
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
      have E : (φ ∘ f.symm)=ᶠ[𝓝 y](fun _=>(1:ℝ)) :=
        (φOutside x (fun H=>xp H.1)).comp_tendsto D
      exact (contDiffAt_const.congr_of_eventuallyEq E).contDiffWithinAt
  refine ⟨φ,φS,φRange,?_,φOutside,?_⟩
  swap
  · intro x hx xb
    rw [show φ x=1-χ (e x) from ite_eq_left hx,χ1 _ xb,sub_self]
  intro y hy
  have T : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
  exact T.mono (fun z hz=>by
    change φ (e.symm z)=1-χ z
    rw [show φ (e.symm z)=1-χ (e (e.symm z)) from ite_eq_left (e.map_target hz), e.right_inv hz])


#print axioms rest_actual_outer_radial_cutoff_without_excluding_inner_ends
end
end EMClassification.Tod3.RestHarmonic
