import integration_tod3.RestActualGeodesicSameChartCovariant
import integration_tod3.RestActualParallelGeodesicConserved
import integration_tod3.RestActualOuterTailNoFirstReach

/-! Clock constancy uses all genuine adapted chart germs, rather
than keeping a finite affine segment in one artificial chart. The
actual ambient covector of the clock makes the local derivative
identities refer to one and the same function on the segment. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function ChartCovariance Tod4 Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

def restMassActualClockVelocity (τ : SpaceTimeModel→ℝ) (c : ℝ→GeodesicState) (r : ℝ) : ℝ :=
  fderiv ℝ τ (c r).1 (c r).2

theorem rest_mass_actual_ambient_clock_velocity_derivative_at_adapted_germ
    (G : Cov2) (V : Set SpaceTimeModel) (I : Set ℝ) (c : ℝ→GeodesicState)
    (arc : TrueGeodesicArc G V c I) (τ : SpaceTimeModel→ℝ)
    (U O : Set SpaceTimeModel) (W : RestActualOriginalMaximalFoliation O)
    (f : SpaceTimeModel→SpaceTimeModel) (Uo : IsOpen U)
    (eq : EqOn G (actualCoordinatePull f W.metric) U)
    (mapF : MapsTo f U O)
    (diff : ∀ x∈U,ContDiffAt ℝ 2 f x)
    (hJ : ∀ x∈U,IsUnit (actualChartJacobian f x).det)
    (clock : EqOn τ (fun x=>f x 0) U)
    (N1 : ∀ z∈O,W.lapse z=1)
    (normal : ∀ z∈O,chartCovariantVectorSlot W.metric W.normal z=0)
    (r : ℝ) (hr : r∈I) (hU : (c r).1∈U) :
    HasDerivAt (τ ∘ fun t=>(c t).1) (restMassActualClockVelocity τ c r) r ∧
    HasDerivAt (restMassActualClockVelocity τ c) 0 r := by
  let I' := I∩{r | (c r).1∈U}
  have small : TrueGeodesicArc G U c I' := fun t ht=>⟨ht.2,(arc t ht.1).2⟩
  have lift := rest_mass_actual_same_affine_geodesic_covariant_under_true_chart W.metric G f
    U O I' Uo eq mapF diff hJ W.connection
    (fun x hx=>isUnit_iff_ne_zero.mpr (W.neg x hx).ne)
    (fun x hx i j=>(((W.metricC i j) x hx).contDiffAt (W.O.mem_nhds hx)).differentiableAt (by simp))
    c small
  have F' (x : SpaceTimeModel) (hx : x∈U) :
      HasFDerivAt τ ((axisRead (0:Ix4)).comp (fderiv ℝ f x)) x := by
    have K := ((axisRead (0:Ix4)).hasFDerivAt).comp x (((diff x hx).differentiableAt (by decide)).hasFDerivAt)
    have E : ∀ᶠ y in 𝓝 x,y∈U := Uo.mem_nhds hx
    exact K.congr_of_eventuallyEq (E.mono (fun _ hy=>clock hy))
  have tV : restMassActualClockVelocity τ c =ᶠ[𝓝 r]
      (fun t=>(restMassActualWrittenGeodesicPush f c t).2 0) := by
    filter_upwards [(arc.position_jet hr).continuousAt.eventually (Uo.mem_nhds hU)] with t ht
    unfold restMassActualClockVelocity restMassActualWrittenGeodesicPush
    rw [(F' (c t).1 ht).fderiv]
    rfl
  refine ⟨?_,?_⟩
  · have h := (F' (c r).1 hU).comp_hasDerivAt_of_eq r (arc.position_jet hr) rfl
    unfold restMassActualClockVelocity
    rw [(F' (c r).1 hU).fderiv]
    exact h
  · exact (rest_mass_actual_geodesic_time_velocity_jet_in_parallel_unit_lapse
      W lift (show r∈I' from ⟨hr,hU⟩) N1 normal).congr_of_eventuallyEq tV

theorem rest_mass_actual_geodesic_clock_and_energy_price_from_jets
    (τ : SpaceTimeModel→ℝ) (G : Cov2) (V : Set SpaceTimeModel)
    (c : ℝ→GeodesicState) (t : ℝ) (A : TrueGeodesicArc G V c (Icc 0 t))
    (hG : RegularWrittenMetric G V)
    (point : ∀ r∈Icc 0 t,
      HasDerivAt (τ ∘ fun s=>(c s).1) (restMassActualClockVelocity τ c r) r ∧
      HasDerivAt (restMassActualClockVelocity τ c) 0 r) :
    ∀ r∈Icc 0 t,
      HasDerivAt (τ ∘ fun s=>(c s).1) (restMassActualClockVelocity τ c 0) r ∧
      chartB G (c r).1 (c r).2 (c r).2=chartB G (c 0).1 (c 0).2 (c 0).2 := by
  intro r hr
  have o (s : ℝ) (hs : s∈Icc 0 r) : s∈Icc 0 t := ⟨hs.1,hs.2.trans hr.2⟩
  have Z (φ : ℝ→ℝ) (d : ∀ s∈Icc 0 r,HasDerivAt φ 0 s) : φ r=φ 0 := by
    have C := rest_mass_actual_lipschitz_scalar_on_closed_prefix φ 0 r hr.1
      (fun s hs=>⟨0,d s hs,by simp⟩)
    rw [zero_mul,abs_nonpos_iff] at C
    exact sub_eq_zero.mp C
  have Q := Z (restMassActualClockVelocity τ c) (fun s hs=>(point s (o s hs)).2)
  exact ⟨Q ▸ (point r hr).1,
    Z (fun s=>chartB G (c s).1 (c s).2 (c s).2) (fun s hs=>A.energy_jet hG (o s hs))⟩

#print axioms rest_mass_actual_ambient_clock_velocity_derivative_at_adapted_germ
#print axioms rest_mass_actual_geodesic_clock_and_energy_price_from_jets
end
end EMClassification.Tod3.RestHarmonic
