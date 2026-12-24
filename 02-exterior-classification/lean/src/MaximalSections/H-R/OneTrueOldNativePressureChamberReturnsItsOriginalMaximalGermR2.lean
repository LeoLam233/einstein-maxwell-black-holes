import C30RTod5NativeOldGraphLimitGermR6
import C30RTod5SameOldRoomFromRealHeightsR3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Metric Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- Further cofinal selection merely changes the recorded index
of the same physical events. It neither changes the returned
native maximal graph nor asks it to agree with a selected
limit derivative of the full sequence. -/
def C30RLead14PhysicalStationaryLimitGerm.returnToTheOriginalSequence
    {A : ActualSpatialMetricAtlas B} {D : ActualFillingNativeADMAtlas A} {s : ℝ}
    {u : ℕ→B→ᵇℝ} {p : B} {y : SpaceModel}
    (i : ℕ→ℕ) (I : Tendsto i atTop atTop)
    (R : C30RLead14PhysicalStationaryLimitGerm A D s (u∘i) p y) :
    C30RLead14PhysicalStationaryLimitGerm A D s u p y where
  W := R.W
  openW := R.openW
  center := R.center
  height := R.height
  smooth := R.smooth
  readHeight := by
    intro z Z
    obtain ⟨j,q,J,Q,H⟩ := R.readHeight z Z
    exact ⟨i∘j,q,I.comp J,Q,H⟩
  strict := R.strict
  divZero := R.divZero

/-- The old bounded-height continuation uses genuine late source
solutions in its original chart. One late positive native pressure
chamber suffices to produce the chart-building R11 germ. The weak
law is supplied by the same filled unprojected residual. -/
theorem c30rTod5_a_real_fixed_filling_positive_native_pressure_chamber_returns_its_own_original_limit_germ
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (p : B) (x : SpaceModel)
    (u : ℕ→B→ᵇℝ) (t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (C : ∀ n p,ContDiffOn ℝ 2 ((u n)∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,D.pressureAdmissible (t n) (u n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual A D (t n) (u n)=0)
    (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>D.metricAt z.1 p z.2 i j) U)
    (gd : ∀ z∈U,(D.metricAt z.1 p z.2).det<0)
    (sym : ∀ z∈U,(D.metricAt z.1 p z.2).transpose=D.metricAt z.1 p z.2)
    (lor : ∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt z.1 p z.2) a b=graphMinkowskiPair (J a) (J b))
    (W : SpaceTimeModel) (ρ : ℝ) (ρp : 0<ρ) (chart : ball x ρ⊆(A.chart p).target)
    (ell : NNReal) (lip : ∀ᶠ n in atTop,LipschitzOnWith ell ((u n)∘(A.chart p).symm) (ball x ρ))
    (R : C30RTod5OldJetRoom (fun t=>D.metricAt t p) U s t (fun n=>(u n)∘(A.chart p).symm) x) :
    Nonempty (C30RLead14PhysicalStationaryLimitGerm A D s u p x) := by
  let d := min R.d (ρ/4)
  let d₁ := 2*d
  let r := min (d/4) 1
  have Rd : 0<R.d := (by linarith only [R.rpos] : 0<3*R.R).trans R.room
  have d0 : 0<d := lt_min Rd (by positivity)
  have dR : d≤R.d := min_le_left _ _
  have r0 : 0<r := lt_min (by positivity) zero_lt_one
  have ρ1 : d₁<ρ := by
    dsimp only [d₁]
    linarith only [show d≤ρ/4 from min_le_right _ _,ρp]
  have r1 : r≤1 := min_le_right _ _
  have wide : 3*r<d := by linarith only [d0,show r≤d/4 from min_le_left _ _]
  have buffer : d<d₁ := by dsimp only [d₁]; linarith only [d0]
  have within : ball x d₁⊆ball x ρ := ball_subset_ball ρ1.le
  obtain ⟨N,tail⟩ := eventually_atTop.mp (R.eventuallyInside.and lip)
  let i := fun n=>N+n
  have il : Tendsto i atTop atTop := tendsto_atTop_mono (fun n=>Nat.le_add_left _ _) tendsto_id
  have E (n : ℕ) := tail (i n) (Nat.le_add_right _ _)
  obtain ⟨Q⟩ := c30rLead14_the_true_compact_stationary_graph_sequence_in_its_native_R11_room_supplies_a_smooth_limit_germ
    A D p x (u∘i) (t∘i) s (fun n p=>C (i n) p) (fun n=>P (i n)) (fun n=>Z (i n)) U Uo R.O
    gs gd sym lor R.event R.pressure W R.P R.pcompact (fun n=>(E n).1.1) R.pins
    (ts.comp il) R.K R.kcompact R.kconvex R.chamber ell r d d₁ R.b
    r0 r1 wide buffer (within.trans chart) (fun n=>(E n).2.mono within)
    (fun n y Y=>(E n).1.2.1 y (closedBall_subset_closedBall dR Y))
    (fun n=>(E n).1.2.2.mono_left (closedBall_subset_closedBall dR))
  exact ⟨Q.returnToTheOriginalSequence i il⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RLead14PhysicalStationaryLimitGerm.returnToTheOriginalSequence
#print axioms EMClassification.Tod4.c30rTod5_a_real_fixed_filling_positive_native_pressure_chamber_returns_its_own_original_limit_germ
