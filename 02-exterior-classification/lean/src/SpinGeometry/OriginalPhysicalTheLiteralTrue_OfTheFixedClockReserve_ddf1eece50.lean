import C30RSeatSpin.OriginalPhysicalTheTrueCoreAngleUsesTheFiniteReceivingRoomsThatActuallyPayItsFixedClockReserve

/-! An installed filling may have different fields outside its true
retained reader. On the reader, literal equality of the written
physical tensor and chosen scalar clock keeps every derivative
in the weighted reserve. This also preserves the actual normalized
gradient observer, with no separate transport choice. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "der" => @normActualOrdinaryPartial SpaceTimeModel _ _

private theorem c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ
    (U : Set SpaceTimeModel) (Uo : IsOpen U) {f g : SpaceTimeModel→ℝ}
    (eq : EqOn f g U) (v : SpaceTimeModel) : EqOn (der f v) (der g v) U := by
  intro x X
  have H : f=ᶠ[𝓝 x]g := (Uo.eventually_mem X).mono (fun y Y=>eq Y)
  change fderiv ℝ f x v=fderiv ℝ g x v
  rw [H.fderiv_eq]

/-- On the same stationary native frame, exact retained tensor and
clock values determine the same inverse pressure, same observer
and all zero/two/three derivative reserves. The proof requires only
a genuine open retained room; no global extension is identified. -/
theorem c30rTod2_the_actual_retained_open_metric_and_scalar_clock_germs_preserve_every_same_written_weighted_reserve_and_observer
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (z : SpaceTimeModel) (Z : z∈U)
    (G G' : Cov2) (θ θ' : SpaceTimeModel→ℝ)
    (met : EqOn G' G U) (clk : EqOn θ' θ U)
    (a b C L : ℝ) (R : C30RLead14OriginalWeightedReserve G θ z a b C L) :
    C30RLead14OriginalWeightedReserve G' θ' z a b C L ∧
    graphActualTemporalObserver G' θ' z=graphActualTemporalObserver G θ z := by
  have H (i j : Ix4) : EqOn (fun x=>G' x i j) (fun x=>G x i j) U :=
    fun y Y=>congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M i j) (met Y)
  have d (u : SpaceTimeModel) : graphMetricD G' z u=graphMetricD G z u := by
    ext i j
    exact c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo (H i j) u Z
  have dd (u v : SpaceTimeModel) : graphMetricDD G' z u v=graphMetricDD G z u v := by
    ext i j
    exact c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo
      (c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo (H i j) u) v Z
  have cc (i : Ix4) :
      EqOn (fun y=>graphActualClockCovector θ' y i) (fun y=>graphActualClockCovector θ y i) U :=
    c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo clk (eAxis i)
  have cov : graphActualClockCovector θ' z=graphActualClockCovector θ z :=
    funext (fun i=>cc i Z)
  have grad : graphActualClockGradient G' θ' z=graphActualClockGradient G θ z := by
    unfold graphActualClockGradient
    rw [cov,met Z]
  have sq : graphActualClockSquare G' θ' z=graphActualClockSquare G θ z := by
    unfold graphActualClockSquare
    rw [cov,grad]
  refine ⟨⟨R.a0,R.b0,R.C0,R.L0,sq.symm ▸ R.hL,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [met Z]
    exact R.gVal
  · rw [met Z]
    exact R.invVal
  · intro i
    rw [d]
    exact R.gFirst i
  · intro i j
    rw [dd]
    exact R.gSecond i j
  · intro i
    rw [cov]
    exact R.clockVal i
  · intro i j
    rw [c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo (cc i) (eAxis j) Z]
    exact R.clockFirst i j
  · intro i j k
    rw [c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo
      (c30rTod2_every_ordinary_derivative_is_the_same_on_the_literal_retained_open_germ U Uo (cc i) (eAxis j)) (eAxis k) Z]
    exact R.clockSecond i j k
  · unfold graphActualTemporalObserver
    rw [sq,grad]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_actual_retained_open_metric_and_scalar_clock_germs_preserve_every_same_written_weighted_reserve_and_observer
