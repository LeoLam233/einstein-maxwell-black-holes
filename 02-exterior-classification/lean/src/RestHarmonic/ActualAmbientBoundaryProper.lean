import integration_tod3.RestActualOuterTailProperFirstEscape
import integration_tod3.RestActualGeodesicSameChartCovariant

/-! Every closure point of the actual stationary region has an
ambient normal-box arc from a nearby exterior point. Its original
clock and one proper end radius suffice to show that the same
ambient arc cannot have a first exit. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem rest_mass_actual_normal_box_no_first_boundary_from_proper_speeds
    {X : Type*} [TopologicalSpace X] [T2Space X] (E : Set X) (Eo : IsOpen E)
    (p : X) (hp : p∈closure E) (e : OpenPartialHomeomorph X SpaceTimeModel)
    (ps : p∈e.source) (G : Cov2) (A : ActualChartIVP G e.target (e p))
    (clock radial : X→ℝ) (R : ℝ)
    (proper : ∀ a c d : ℝ,IsCompact (E∩{y | |clock y-a|≤c ∧ radial y≤d}))
    (speed : ∀ c : ℝ→GeodesicState,TrueGeodesicArc G e.target c (Icc 0 1)→
      let b := fun t=>e.symm (c t).1
      b 0∈E→
      ∃ C D : ℝ,0≤C ∧ 0≤D ∧
      ∀ t∈Icc (0:ℝ) 1,MapsTo b (Icc 0 t) E→
        (∀ s∈Icc 0 t,∃ d,HasDerivAt (clock ∘ b) d s ∧ |d|≤C) ∧
        ContinuousOn (radial ∘ b) (Icc 0 t) ∧
        ∀ s∈Ioo 0 t,R<radial (b s)→∃ d,HasDerivAt (radial ∘ b) d s ∧ |d|≤D) :
    p∈E := by
  obtain ⟨box⟩ := A.normalBox_exists
  have pC : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds ps)
  let _ : NeBot (𝓝[E] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have N : ∀ᶠ x in 𝓝[E] p,x∈e.source ∧ e x∈Metric.ball (e p) box.r ∧ x∈E := by
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds ps),
      nhdsWithin_le_nhds (pC.eventually (Metric.ball_mem_nhds (e p) box.r_pos)),self_mem_nhdsWithin]
      with x hs hy hx
    exact ⟨hs,hy,hx⟩
  obtain ⟨x,xs,xb,xE⟩ := N.exists
  let v := box.log (e x) (e p)
  let c := A.unitArc (e x,v)
  let b := fun t=>e.symm (c t).1
  have yc := box.geodesic_to xb (Metric.mem_ball_self box.r_pos)
  have c0 : c 0=(e x,v) := yc.1
  have c1 : (c 1).1=e p := yc.2.1
  have arc : TrueGeodesicArc G e.target c (Icc (0:ℝ) 1) := fun t ht=>
    yc.2.2 t ⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2⟩
  have bd : MapsTo (fun t=>(c t).1) (Icc (0:ℝ) 1) e.target := fun t ht=>(arc t ht).1
  have cC : ContinuousOn c (Icc 0 1) := fun r hr=>(arc r hr).2.continuousAt.continuousWithinAt
  have bC : ContinuousOn b (Icc 0 1) := e.symm.continuousOn.comp cC.fst bd
  have b0 : b 0=x := by unfold b; rw [c0,e.left_inv xs]
  have b1 : b 1=p := by unfold b; rw [c1,e.left_inv ps]
  have bE : b 0∈E := b0.symm ▸ xE
  obtain ⟨C,D,C0,D0,W⟩ := speed c arc bE
  have S := rest_mass_actual_tail_proper_control_of_ambient_prefix E Eo b bC bE clock radial R C D
    C0 D0 (proper _ _ _) W
  exact b1 ▸ S (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

#print axioms rest_mass_actual_normal_box_no_first_boundary_from_proper_speeds
end
end EMClassification.Tod3.RestHarmonic
