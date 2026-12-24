import integration_tod3.RestActualOuterCutoffWithInnerEnds
import integration_tod3.RestActualOneEndLapseEnergy

/-! A section with one actual exterior chart and compact radial
cores has a global proper smooth radius. The associated stationary
time/radius sublevel sets are compact in the real spacetime,
including when that spacetime is considered as a proper extension. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_no_inner_spatial_proper_radius
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (p : Y)
    (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (R a b : ℝ) (Ra : R<a) (a0 : 0<a) (ab : a<b)
    (closedTail : IsClosed {x : Y | x∈(A.chart p).source ∧ a≤‖A.chart p x‖})
    (compactCore : ∀ B>R,IsCompact {x : Y | ¬ (x∈(A.chart p).source ∧ B<‖A.chart p x‖)}) :
    ∃ ρ : Y→ℝ,Continuous ρ ∧ (∀ t,IsCompact {x | ρ x≤t}) ∧
      (∀ x∈(A.chart p).source,b≤‖A.chart p x‖→ρ x=‖A.chart p x‖) ∧
      ∀ x∉{y : Y | y∈(A.chart p).source ∧ a≤‖A.chart p y‖},ρ=ᶠ[𝓝 x](fun _=>(0:ℝ)) := by
  let e := A.chart p
  obtain ⟨φ,φs,_,_,off,far⟩ := rest_actual_outer_radial_cutoff_without_excluding_inner_ends A p smooth
    a b a0 ab closedTail
  let ρ := fun x=>(1-φ x)*‖e x‖
  have ρoff (x : Y) (hx : x∉{y : Y | y∈e.source ∧ a≤‖e y‖}) :
      ρ=ᶠ[𝓝 x](fun _=>(0:ℝ)) := (off x hx).mono (fun y hy=>by
    change (1-φ y)*‖e y‖=0
    change φ y=1 at hy
    rw [hy,sub_self,zero_mul])
  have ρfar (x : Y) (hx : x∈e.source) (hr : b≤‖e x‖) : ρ x=‖e x‖ := by
    change (1-φ x)*‖e x‖=‖e x‖
    rw [far x hx hr,sub_zero,one_mul]
  have φC := rest_actual_native_written_smooth_is_continuous φ φs
  have ρC : Continuous ρ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x∈e.source
    · exact (continuousAt_const.sub φC.continuousAt).mul
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).norm
    · exact continuousAt_const.congr (ρoff x (fun h=>hx h.1)).symm
  refine ⟨ρ,ρC,?_,ρfar,ρoff⟩
  intro t
  let B := max b t+1
  have RB : R<B := (Ra.trans ab).trans_le ((le_max_left b t).trans (le_add_of_nonneg_right zero_le_one))
  have BK := compactCore B RB
  apply BK.of_isClosed_subset (isClosed_le ρC continuous_const)
  intro x hx H
  change ρ x≤t at hx
  have Bb : b≤B := (le_max_left b t).trans (le_add_of_nonneg_right zero_le_one)
  have Bt : t≤B := (le_max_right b t).trans (le_add_of_nonneg_right zero_le_one)
  rw [ρfar x H.1 (Bb.trans H.2.le)] at hx
  exact not_le_of_gt (Bt.trans_lt H.2) hx

theorem rest_mass_actual_stationary_time_and_proper_radius_sublevels_compact
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (embed : ℝ×Y→X) (EC : Continuous embed) (clock radial : X→ℝ) (ρ : Y→ℝ)
    (ρC : Continuous ρ) (ρK : ∀ t,IsCompact {y | ρ y≤t})
    (timeRead : ∀ t y,clock (embed (t,y))=t)
    (radRead : ∀ t y,radial (embed (t,y))=ρ y)
    (a b c d : ℝ) :
    IsCompact (range embed ∩ {x | |clock x-a|≤c ∧ |radial x-b|≤d}) := by
  let K := {y | |ρ y-b|≤d}
  have Kc : IsCompact K := (ρK (b+d)).of_isClosed_subset
    (isClosed_le ((ρC.sub continuous_const).abs) continuous_const) (fun y hy=>by
      have F : |ρ y-b|≤d := hy
      have H := (abs_le.mp F).2
      change ρ y≤b+d
      linarith only [H])
  let P := Icc (a-c) (a+c) ×ˢ K
  have Pc : IsCompact P := isCompact_Icc.prod Kc
  have R : range embed ∩ {x | |clock x-a|≤c ∧ |radial x-b|≤d}=embed '' P := by
    ext x
    constructor
    · rintro ⟨⟨⟨t,y⟩,rfl⟩,J⟩
      change |clock (embed (t,y))-a|≤c ∧ |radial (embed (t,y))-b|≤d at J
      rw [timeRead,radRead] at J
      have h := abs_le.mp J.1
      exact ⟨(t,y),⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,J.2⟩,rfl⟩
    · rintro ⟨⟨t,y⟩,h,rfl⟩
      refine ⟨⟨⟨t,y⟩,rfl⟩,?_⟩
      change |clock (embed (t,y))-a|≤c ∧ |radial (embed (t,y))-b|≤d
      rw [timeRead,radRead]
      exact ⟨abs_le.mpr ⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,h.2⟩
  rw [R]
  exact Pc.image EC

#print axioms rest_mass_actual_no_inner_spatial_proper_radius
#print axioms rest_mass_actual_stationary_time_and_proper_radius_sublevels_compact
end
end EMClassification.Tod3.RestHarmonic
