import C30RSeatSpin.OriginalPhysicalTheSameTwoTemporalClocksPayTheirRealObserverCrossAngleFromTheirOwnMeasuredInverseRows

/-! The native annular angle may be measured against the actual
timelike co-rotating column rather than a gradient. On a fixed
true rim only its coordinate size and unit normalization enter
the comparison with the same fixed core clock. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

/-- One same physical observer vector, not required to come from
a separate clock, has uniformly bounded pairing with the actual
fixed temporal observer. Only the values of its true columns
and the fixed clock gradient reserve enter the bound. -/
theorem c30rTod2_the_same_measured_rim_unit_observer_pays_its_cross_angle_with_the_fixed_core_gradient_from_its_true_coordinate_price
    (G : Cov2) (z W : SpaceTimeModel) (θ : SpaceTimeModel→ℝ)
    (a b C L M : ℝ) (R : C30RLead14OriginalWeightedReserve G θ z a b C L)
    (D : IsUnit (G z).det) (M₀ : 0≤M) (cols : ∀ i,|W i|≤M) :
    |chartB G z W (graphActualTemporalObserver G θ z)|≤4*(M*C)/Real.sqrt L := by
  let q := graphActualClockSquare G θ z
  have qp : 0<q := R.L0.trans_le R.hL
  have hL : 0<Real.sqrt L := Real.sqrt_pos.mpr R.L0
  have mL : q^(-(1/2):ℝ)≤(Real.sqrt L)⁻¹ := by
    rw [Real.rpow_neg qp.le,←Real.sqrt_eq_rpow]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr qp) hL).mpr (Real.sqrt_le_sqrt R.hL)
  have f : fderiv ℝ θ z W=∑ i : Ix4,W i*graphActualClockCovector θ z i := by
    conv_lhs => rw [←sum_smul_eAxis W]
    simp only [map_sum,map_smul,smul_eq_mul] <;> rfl
  have df : |fderiv ℝ θ z W|≤4*(M*C) := by
    rw [f]
    calc
      _ ≤ ∑ i : Ix4,|W i*graphActualClockCovector θ z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Ix4,M*C := by
        refine Finset.sum_le_sum (fun i _=>?_ )
        rw [abs_mul]
        exact mul_le_mul (cols i) (R.clockVal i) (abs_nonneg _) M₀
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have pair := c30rLead14_actual_clock_observer_pairs_with_the_original_clock G θ z W D
  change chartB G z W (graphActualTemporalObserver G θ z)=
    -q^(-(1/2):ℝ)*fderiv ℝ θ z W at pair
  rw [pair,abs_mul,abs_neg,abs_of_nonneg (Real.rpow_nonneg qp.le _)]
  calc
    _ ≤ (Real.sqrt L)⁻¹*(4*(M*C)) := mul_le_mul mL df (abs_nonneg _) (inv_nonneg.mpr hL.le)
    _ = _ := by ring

/-- The actual rim graph angle is carried to the chosen fixed
comparison height without a second gradient clock. It is the
same graph unit normal at the same event and the true native
rim observer, with no orientation/shift rereading. -/
theorem c30rTod2_the_same_actual_annular_graph_angle_controls_its_fixed_core_comparison_angle_using_any_true_native_unit_observer
    (G : Cov2) (z n W : SpaceTimeModel) (θ : SpaceTimeModel→ℝ)
    (a b C L M m : ℝ) (R : C30RLead14OriginalWeightedReserve G θ z a b C L)
    (D : IsUnit (G z).det) (S : (G z).transpose=G z)
    (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b))
    (nn : chartB G z n n= -1) (WW : chartB G z W W= -1)
    (M₀ : 0≤M) (m₀ : 0≤m) (cols : ∀ i,|W i|≤M)
    (rim : -chartB G z n W∈Ioc 0 m) :
    |chartB G z n (graphActualTemporalObserver G θ z)|≤2*m*(4*(M*C)/Real.sqrt L) := by
  let V := graphActualTemporalObserver G θ z
  let g := chartB G z
  let E := 4*(M*C)/Real.sqrt L
  have sym (a b : SpaceTimeModel) : g a b=g b a :=
    c30rLead14_written_symm_of_same_matrix G z a b
      (fun i k=>(congrArg (fun X : Matrix Ix4 Ix4 ℝ=>X i k) S).symm)
  have vu : g V V= -1 := actualGraph_temporalObserver_unit G θ z D (R.L0.trans_le R.hL)
  have bnd : |g W V|≤E :=
    c30rTod2_the_same_measured_rim_unit_observer_pays_its_cross_angle_with_the_fixed_core_gradient_from_its_true_coordinate_price
      G z W θ a b C L M R D M₀ cols
  have no : -g V W≠0 := by
    intro z0
    have v0 : graphMinkowskiPair (J V) (J V)<0 := by rw [←F,vu]; norm_num
    have w0 : graphMinkowskiPair (J W) (J W)<0 := by rw [←F,WW]; norm_num
    have pair0 : graphMinkowskiPair (J V) (J W)=0 := by rw [←F]; linarith only [z0]
    exact c30rTod5_written_timelike_pair_does_not_vanish (J V) (J W) v0 w0 pair0
  have est (U : SpaceTimeModel) (uu : g U U= -1) (nU : 0< -g U W) (B : -g U W≤E) :
      |g n U|≤2*m*E := by
    obtain ⟨hp,h⟩ := c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
      G z n W U S J F nn WW uu rim.1 nU
    change |g n U|≤_
    rw [abs_of_nonpos (by linarith only [hp])]
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left rim.2 (by norm_num)) B nU.le (mul_nonneg (by norm_num) m₀))
  by_cases pos : 0< -g V W
  · apply est V vu pos
    rw [sym V W,←abs_of_nonpos (by rw [sym W V]; linarith only [pos] : g W V≤0)]
    exact bnd
  · have vneg : 0< -g (-V) W := by
      simp only [map_neg,_root_.neg_apply,neg_neg]
      exact lt_of_le_of_ne (by linarith only [not_lt.mp pos]) (fun H=>no (by linarith only [H]))
    have vu' : g (-V) (-V)= -1 := by simpa only [map_neg,_root_.neg_apply,neg_neg] using vu
    have vB : -g (-V) W≤E := by
      simp only [map_neg,_root_.neg_apply,neg_neg]
      rw [sym V W,←abs_of_nonneg (by rw [sym W V]; linarith only [not_lt.mp pos] : 0≤g W V)]
      exact bnd
    simpa only [map_neg,abs_neg] using est (-V) vu' vneg vB

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_measured_rim_unit_observer_pays_its_cross_angle_with_the_fixed_core_gradient_from_its_true_coordinate_price
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_annular_graph_angle_controls_its_fixed_core_comparison_angle_using_any_true_native_unit_observer
