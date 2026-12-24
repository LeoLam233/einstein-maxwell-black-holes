import C30RTod5ThePhysicalSharpClockAndOneTrueFixedComparisonActuallyProduceTheLocalCompactOrbitRoomR5
import C30RLead14TrueClockTiltR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology BoundedContinuousFunction ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_original_cap_clock_additive_origin_ignores_no_actual_derivative
    (G : Cov2) (c : ℝ) (z : SpaceTimeModel) :
    let σ := c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c
    (fderiv ℝ σ z=axisRead 0) ∧
    graphActualClockSquare G σ z= -((G z)⁻¹ 0 0) ∧
    graphActualTemporalObserver G σ z=graphActualTemporalObserver G (axisRead 0) z := by
  intro σ
  have s : σ=(fun z=>axisRead 0 z+c) := by
    funext z
    change axisRead 0 z-0+c=axisRead 0 z+c
    rw [sub_zero]
  have f : fderiv ℝ σ z=axisRead 0 := by
    rw [s,((axisRead 0).hasFDerivAt.add_const c).fderiv]
  have cov : graphActualClockCovector σ z=graphActualClockCovector (axisRead 0) z := by
    unfold graphActualClockCovector chartPartial
    rw [f,ContinuousLinearMap.fderiv]
  have sq : graphActualClockSquare G σ z=graphActualClockSquare G (axisRead 0) z := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [cov]
  refine ⟨f,sq.trans (c30rLead14_written_time_axis_square_is_the_true_inverse_slot G z),?_⟩
  unfold graphActualTemporalObserver graphActualClockGradient
  rw [sq,cov]

/-- The cap band's actual temporal \`τ\` selects a genuine affine
clock column in its own physical chart. Adding the height origin
changes no derivatives, pressure, or observer of that graph.
The same cutoff tensor feeds the local no-bad-height argument:
this never assumes that the Killing column is timelike or that
any of the cap bands satisfies the physical field equations. -/
theorem c30rTod5_the_true_joined_temporal_cap_and_its_own_weighted_angles_produce_the_original_native_observer_room
    (G : ℝ→Cov2) (t : ℕ→ℝ) (u : ℕ→SpaceModel→ℝ)
    (s : ℝ) (x : SpaceModel) (V₀ V : Set SpaceModel) (Vo : IsOpen V) (Vsub : V⊆V₀)
    (N : ℕ) (U : Set (ℝ×SpaceModel)) (Uo : IsOpen U) (SX : (s,x)∈U)
    (UV : MapsTo Prod.snd U V)
    (c lo hi M : ℝ) (M₀ : 0≤M)
    (jet : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j)
      ((fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' U))
    (tensor : ∀ z∈((fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' U),
      (G z.1 z.2).det<0 ∧ (G z.1 z.2).transpose=G z.1 z.2 ∧
      ∃ A : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (A a) (A b))
    (stat : ∀ z∈U,∀ h : ℝ,G z.1 (actualAxisRepack.symm (0,z.2))=G z.1 (actualAxisRepack.symm (h,z.2)))
    (time : ((G s (actualAxisRepack.symm (0,x)))⁻¹) 0 0<0)
    (H : ∀ n≥N,∀ y∈V,u n y∈Icc lo hi)
    (angle : ∀ n≥N,∀ y,(t n,y)∈U→
      let z := actualGraphTiltedRepackImmersion (u n) y
      let n₀ := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (u n)) z
      let A := -chartB (G (t n)) z n₀ (graphActualTemporalObserver (G (t n)) (axisRead 0) z)
      0<A∧A≤M) :
    Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t u s x V₀ N) := by
  let p := actualAxisRepack.symm ((0:ℝ),x)
  have src : (s,p)∈((fun z : ℝ×SpaceTimeModel=>(z.1,(actualAxisRepack z.2).2)) ⁻¹' U) := by
    change (s,(actualAxisRepack p).2)∈U
    simpa only [p,ContinuousLinearEquiv.apply_symm_apply] using SX
  have D : IsUnit (G s p).det := isUnit_iff_ne_zero.mpr (tensor (s,p) src).1.ne
  obtain ⟨v,T⟩ := c30rLead14_own_temporal_clock_chooses_one_genuine_constant_tilt (G s) p D time
  let σ := c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c
  let W := actualAxisRepack.symm ((1:ℝ),v)
  have f := (c30rTod5_original_cap_clock_additive_origin_ignores_no_actual_derivative (G s) c p)
  have Q : 0<graphActualClockSquare (G s) σ p := by rw [f.2.1]; exact neg_pos.mpr time
  have w : 0<fderiv ℝ σ p W := by
    rw [f.1]
    change 0<(actualAxisRepack W).1
    rw [show W=actualAxisRepack.symm (1,v) from rfl,ContinuousLinearEquiv.apply_symm_apply]
    norm_num
  refine c30rTod5_one_real_fixed_comparison_clock_and_original_sharp_family_produce_the_local_bad_height_orbit_room
    G t u s x V₀ V Vo Vsub N U Uo SX UV (fun _=>0) contDiffOn_const c lo hi M M₀ v
    jet tensor stat Q T w H ?_
  intro n Nn y Y
  let z := actualGraphTiltedRepackImmersion (u n) y
  let ν := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (u n)) z
  let A (w : SpaceTimeModel→ℝ) : ℝ := -chartB (G (t n)) z ν (graphActualTemporalObserver (G (t n)) w z)
  have fix : A (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c)=A (axisRead 0) := by
    unfold A
    rw [(c30rTod5_original_cap_clock_additive_origin_ignores_no_actual_derivative (G (t n)) c z).2.2]
  change 0<A (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c) ∧
    A (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c)≤M
  rw [fix]
  exact angle n Nn y Y

#print axioms c30rTod5_the_true_joined_temporal_cap_and_its_own_weighted_angles_produce_the_original_native_observer_room
end
end EMClassification.Tod4
