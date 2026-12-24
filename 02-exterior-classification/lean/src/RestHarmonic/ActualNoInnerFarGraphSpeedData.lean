import integration_tod3.RestActualSameGraphLapseOuterFlux
import integration_tod3.RestActualSpatialInverseEllipticity
import integration_tod3.RestActualParallelGraphSpatialSpeed

/-! The one actual original graph far tail, including its height
correction, retains a uniform lower Euclidean metric bound.
The true stationary shift of a unit-lapse chart is bounded by
its mixed metric row and this same coercivity. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford RestNewton Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_original_same_far_graph_Euclidean_coercivity
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (D : RestActualCriticalPhysicalData C τ S) (W : RestMassOriginalPhysicalGraphFar C τ) :
    ∃ R≥W.R,∀ x : SpaceModel,R<‖x‖→∀ v : SpaceModel,
      (1/2:ℝ)*‖v‖^2≤endMatrixPair (W.h x) v v := by
  obtain ⟨A,A0,B⟩ := rest_actual_critical_native_state_has_common_pure_C1 D
  let K := A+2*A^2+2*W.wBound^2
  let R := max (max W.R (2*D.radius)) (max S (max 1 (max (2*A+1) (18*K+1))))
  refine ⟨R,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro x hx v
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let g := C.metric z
  let f := restMassSameWrittenF C τ x
  let w := restMassSamePhysicalGraphShift C τ W.v x
  have hA := (le_max_left _ _).trans_lt hx
  have hB := (le_max_right _ _).trans_lt hx
  have hW : W.R<r := (le_max_left _ _).trans_lt hA
  have hr1 : 1<r := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hB)
  have hr0 : 0<r := zero_lt_one.trans hr1
  have hrad : 2*D.radius<r := (le_max_right _ _).trans_lt hA
  have h2 : 2*A+1<r := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hB))
  have hK : 18*K+1<r := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hB))
  have b00 := (B x (max_lt hrad hr1) (.inl (0,0))).1
  have Ahalf : A/r≤1/2 := (div_le_iff₀ hr0).mpr (by linarith only [h2])
  have P : |C.state τ (.inl (0,0)) x|≤1/2 := b00.trans Ahalf
  have fa : 1/2≤f := by
    change 1/2≤1-C.state τ (.inl (0,0)) x
    linarith only [(le_abs_self _).trans P]
  have f0 : 0<f := (by norm_num : (0:ℝ)<1/2).trans_le fa
  have f2 : |f|≤2 := by
    rw [abs_of_pos f0]
    change 1-C.state τ (.inl (0,0)) x≤2
    linarith only [(abs_le.mp P).1]
  have fi2 : |f⁻¹|≤2 := by
    rw [abs_of_pos (inv_pos.mpr f0),←one_div]
    exact (div_le_iff₀ f0).mpr (by linarith only [fa])
  have m (i : Ix3) : |g 0 i.succ|≤A/r := by
    have T := (B x (max_lt hrad hr1) (.inl (0,i.succ))).1
    change |g 0 i.succ-originalRestFlatMetric 0 i.succ|≤A/r at T
    rwa [(rest_actual_flat_time0_and_mixed i).2,sub_zero] at T
  have pp (i : Ix3) : |w i|≤W.wBound/r := (W.wRates x hW i).1
  have H (i j : Ix3) : |W.h x i j-(if i=j then 1 else 0)|≤1/18 := by
    have M : W.h x i j=g i.succ j.succ+f⁻¹*(g 0 i.succ*g 0 j.succ)-f*w i*w j := by
      rw [W.sameMetric x hW i j]
      have E : restMassSameWrittenGamma C τ x i j=f*g i.succ j.succ+g 0 i.succ*g 0 j.succ := by
        unfold restMassSameWrittenGamma restActualPhysicalOrbitMetric
        rw [Matrix.of_apply,←rest_mass_same_written_f_is_Killing_norm]
      rw [E]
      change f⁻¹*(f*g i.succ j.succ+g 0 i.succ*g 0 j.succ)-f*w i*w j=_
      field_simp [f0.ne']
    have Z : |g i.succ j.succ-(if i=j then 1 else 0)|≤A/r := by
      have T := (B x (max_lt hrad hr1) (.inl (i.succ,j.succ))).1
      change |g i.succ j.succ-originalRestFlatMetric i.succ j.succ|≤A/r at T
      rw [show originalRestFlatMetric i.succ j.succ=(if i=j then (1:ℝ) else 0) from by
        fin_cases i <;> fin_cases j <;> norm_num [originalRestFlatMetric,Matrix.diagonal_apply]] at T
      exact T
    have q1 : |f⁻¹*(g 0 i.succ*g 0 j.succ)|≤2*(A/r)*(A/r) := by
      rw [abs_mul,abs_mul]
      calc
        _≤2*((A/r)*(A/r)) := mul_le_mul fi2 (mul_le_mul (m i) (m j) (abs_nonneg _) (div_nonneg A0 hr0.le))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        _=_ := by ring
    have q2 := rest_abs_mul_three f (w i) (w j) 2 (W.wBound/r) (W.wBound/r) f2 (pp i) (pp j)
    rw [M,show g i.succ j.succ+f⁻¹*(g 0 i.succ*g 0 j.succ)-f*w i*w j-(if i=j then 1 else 0)=
      (g i.succ j.succ-(if i=j then 1 else 0))+f⁻¹*(g 0 i.succ*g 0 j.succ)-f*w i*w j by ring]
    refine (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add Z q1)) q2).trans ?_)
    have qA : A/r≤A := (div_le_iff₀ hr0).mpr (le_mul_of_one_le_right A0 hr1.le)
    have qW : W.wBound/r≤W.wBound :=
      (div_le_iff₀ hr0).mpr (le_mul_of_one_le_right W.wBound_nonneg hr1.le)
    calc
      _≤A/r+2*(A/r)*A+2*(W.wBound/r)*W.wBound := by
        have a0 : 0≤2*(A/r) := mul_nonneg (by norm_num) (div_nonneg A0 hr0.le)
        have w0 : 0≤2*(W.wBound/r) := mul_nonneg (by norm_num) (div_nonneg W.wBound_nonneg hr0.le)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left qA a0))
          (mul_le_mul_of_nonneg_left qW w0)
      _=K/r := by unfold K; ring
      _≤1/18 := (div_le_iff₀ hr0).mpr (by linarith only [hK])
  exact rest_actual_spatial_coercivity_from_entry_price (W.h x) v H

theorem rest_mass_actual_unit_lapse_written_shift_from_true_mixed_row
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (z : SpaceTimeModel) (hz : z∈U)
    (N1 : W.lapse z=1) (m B : ℝ) (m0 : 0<m) (B0 : 0≤B)
    (force : ∀ d : SpaceModel,m*‖d‖^2≤endMatrixPair (restMassPhysicalSpatialBlock W.metric z) d d)
    (mixed : ∀ i : Ix3,|W.metric z 0 i.succ|≤B) :
    ‖restActualGraphProjection (eAxis 0-W.normal z)‖≤3*B/m := by
  let X := eAxis 0-W.normal z
  let v := restActualGraphProjection X
  let g := chartB W.metric z
  have lower (u : SpaceTimeModel) : g (W.normal z) u= -(u 0) := by
    have E := rest_mass_foliation_normal_covector_reads_time W.metric W.normal W.lapse z u (W.lower z hz)
    rw [N1,neg_mul,one_mul] at E
    exact E
  have n0 : W.normal z 0=1 := by
    have h := W.unit z hz
    change g (W.normal z) (W.normal z)= -1 at h
    rw [lower] at h
    linarith only [h]
  have X0 : X 0=0 := by change 1-W.normal z 0=0; rw [n0,sub_self]
  have Xv : restSpatialToSpaceTime v=X :=
    rest_mass_actual_written_spatial_lift_right_on_time_zero X X0
  have P := force v
  rw [←rest_mass_actual_spatial_lift_pair_only_true_spatial_block,Xv] at P
  have E : g X X=g (eAxis 0) X := by
    have Q := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L X) (map_sub g (eAxis 0) (W.normal z))
    simp only [_root_.sub_apply,lower,X0,neg_zero,sub_zero] at Q
    exact Q
  have S : g (eAxis 0) X=∑ i : Ix3,v i*W.metric z 0 i.succ := by
    let R := (g (eAxis 0)).comp restSpatialToSpaceTime
    have T := congrArg R (sum_smul_endUnitAxis v)
    simp only [map_sum,map_smul,smul_eq_mul] at T
    calc
      _=R v := congrArg (g (eAxis 0)) Xv.symm
      _=∑ i : Ix3,v i*R (endUnitAxis i) := T.symm
      _=_ := by
        apply Finset.sum_congr rfl
        intro i _
        change v i*g (eAxis 0) (restSpatialToSpaceTime (endUnitAxis i))=_
        have E : restSpatialToSpaceTime (endUnitAxis i)=eAxis i.succ := by
          apply PiLp.ext
          intro j
          refine Fin.cases ?_ (fun k=>?_) j
          · change 0=(eAxis i.succ) 0
            simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]
          · change endUnitAxis i k=(eAxis i.succ) k.succ
            simp [endUnitAxis,eAxis,eq_comm]
        rw [E]
        exact congrArg (fun x : ℝ =>v i*x) (chartB_axes _ _ _ _)
  have T : g (eAxis 0) X≤3*B*‖v‖ := by
    rw [S]
    calc
      _≤∑ i : Ix3,‖v‖*B := Finset.sum_le_sum (fun i _=>
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le v i) (mixed i) (abs_nonneg _) (norm_nonneg _)))
      _=_ := by norm_num; ring
  rw [E] at P
  change ‖v‖≤3*B/m
  by_cases h : v=0
  · rw [h,norm_zero]
    positivity
  have v0 := norm_pos_iff.mpr h
  refine (le_div_iff₀ m0).mpr ?_
  apply (le_of_mul_le_mul_right ?_ v0)
  calc
    _=m*‖v‖^2 := by ring
    _≤_ := P.trans T

#print axioms rest_mass_original_same_far_graph_Euclidean_coercivity
#print axioms rest_mass_actual_unit_lapse_written_shift_from_true_mixed_row
end
end EMClassification.Tod3.RestHarmonic
