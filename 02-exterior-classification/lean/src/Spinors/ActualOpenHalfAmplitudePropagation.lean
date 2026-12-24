import integration_tod3.SpinActualOpenHalfMeasure
import integration_tod3.SpinActualNativeSquaredAmplitudePropagation

/-! Propagate the compact Dirac annihilator separately in each
connected open half. Continuity of the spin amplitude, not a
reflected Maxwell differentiability assumption, covers the seam. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000

theorem actual_physical_smooth_square_amplitude_zero_propagates_on_true_open
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (W : Set M) (Wo : IsOpen W) (Wp : IsPreconnected W)
    (U : M→ℝ) (Uc : Continuous U) (Un : ∀ x,0≤U x)
    (Us : ∀ p,ContDiffOn ℝ ∞ (U ∘ (A.chart p).symm) (A.chart p).target)
    (E : M→SpaceModel→Tangent)
    (Ec : ∀ p j,ContinuousOn (fun x=>E p x j) (A.halfWrittenTarget W p))
    (sy : ∀ p x,x∈(A.chart p).target→∀ j k,A.metric p x j k=A.metric p x k j)
    (po : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (D : ∀ p x,x∈A.halfWrittenTarget W p→
      actualNativeFrameD (A.metric p) (U ∘ (A.chart p).symm) x=
        (2*U ((A.chart p).symm x)) • E p x)
    (z : M) (zw : z∈W) (zz : U z=0) :
    ∀ x∈W,U x=0 := by
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp Wp
  let f : W→ℝ := fun x=>U x
  have loc (x : W) (x0 : f x=0) : ∃ S∈𝓝 x,∀ y∈S,f y=0 := by
    let p : M := x.val
    let e := A.chart p
    let y := e p
    let O := A.halfWrittenTarget W p
    have ym : y∈O := by
      refine ⟨e.map_source (A.memSource p),?_⟩
      change e.symm (e p)∈W
      rw [e.left_inv (A.memSource p)]
      exact x.property
    have Oo := A.halfWrittenTarget_open W Wo p
    obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp Oo _ ym
    let V := Metric.ball y r
    have wy : y∈V := Metric.mem_ball_self rp
    let Q := e.source∩e ⁻¹' V
    have Qo : IsOpen Q := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have xQ : p∈Q := ⟨A.memSource p,wy⟩
    let u := U ∘ e.symm
    let k := actualNativeElectricCoefficient (A.metric p) (E p)
    have ht : O⊆e.target := inter_subset_left
    have H (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>A.metric p y i j) O :=
      (A.metricSmooth p i j).mono ht
    have kc (v : SpaceModel) : ContinuousOn (fun z=>k z v) V :=
      (actual_native_electric_coefficient_continuous_on O (A.metric p) (E p) v H
        (fun z hz=>sy p z (ht hz)) (fun z hz=>po p z (ht hz)) (Ec p)).mono hr
    have ud (z : SpaceModel) (hz : z∈V) : DifferentiableAt ℝ u z :=
      (((Us p) z (ht (hr hz))).contDiffAt (e.open_target.mem_nhds (ht (hr hz)))).differentiableAt (by simp)
    have d (z : SpaceModel) (hz : z∈V) (v : SpaceModel) :
        (fderiv ℝ u z) v=k z v*u z :=
      actual_native_parallel_amplitude_axis_to_true_direction (A.metric p) (E p) u z
        (sy p z (ht (hr hz))) (po p z (ht (hr hz))) (D p z (hr hz)) v
    refine ⟨Subtype.val ⁻¹' Q,continuous_subtype_val.continuousAt.eventually (Qo.mem_nhds xQ),?_⟩
    intro w hw
    change w.val∈Q at hw
    have eq := (actual_local_parallel_scalar_convex_chart V (convex_ball _ _) u k kc ud d wy hw.2).2
    have zx : u y=f x := congrArg U (e.left_inv (A.memSource p))
    have zw' : u (e w)=f w := congrArg U (e.left_inv hw.1)
    exact zw'.symm.trans (eq (zx.trans x0))
  have C := actual_parallel_scalar_connected_alternative f (Uc.comp continuous_subtype_val)
    (fun x=>Un x) loc
  rcases C with hn|hp
  · exact fun x hx=>hn ⟨x,hx⟩
  · exact False.elim ((hp ⟨z,zw⟩).ne' zz)

theorem actual_physical_double_zero_from_same_amplitude_on_both_open_halves
    {M : Type*} [TopologicalSpace M] (W₁ W₂ : Set M)
    (cover : closure (W₁∪W₂)=univ) (f : M→ℝ) (C : Continuous f)
    (h₁ : ∀ x∈W₁,f x=0) (h₂ : ∀ x∈W₂,f x=0) :
    ∀ x,f x=0 := by
  let Z := f ⁻¹' ({0}:Set ℝ)
  have Zc : IsClosed Z := isClosed_singleton.preimage C
  have sub : W₁∪W₂⊆Z := by
    intro x hx
    rcases hx with hx|hx
    · exact h₁ x hx
    · exact h₂ x hx
  have h := closure_minimal sub Zc
  rw [cover] at h
  exact fun x=>h (mem_univ x)

#print axioms actual_physical_smooth_square_amplitude_zero_propagates_on_true_open
#print axioms actual_physical_double_zero_from_same_amplitude_on_both_open_halves
end
end EMClassification.Tod3.SpinClifford