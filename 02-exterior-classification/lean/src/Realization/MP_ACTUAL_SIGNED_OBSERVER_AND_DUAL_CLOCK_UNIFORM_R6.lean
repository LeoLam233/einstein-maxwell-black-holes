import TOD2_REALIZATION_MP_ACTUAL_SIGNED_UNIFORM_COMPACT_PHYSICAL_COLLAR
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_ANALYTIC_ALL_ROWS_R10

/-! One real clock constant and one uniform physical spherical
radial width at each original MP centre. Both original signs
are handled by the same signed coefficients and true root. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace KNConverse
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
local notation "V" => KNModelVelocity
variable {k:ℕ}

def mpActualSignedRadialKernelCoefficient (P:MPCenters k) (i:Fin k) (ε C:ℝ) (x:ℝ×Spatial) : ℝ :=
  P.mpSignedCollarMetricTime i x*(ε*C)^2+
    2*P.mpSignedCollarMetricCross i ε x*(ε*C)+P.mpSignedCollarMetricRadial i x

theorem mp_actual_original_uniform_signed_radius_clock_observer_and_same_T
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (eps:ε^2=1) :
    ∃ C>0,∃δ>0,∀(r:ℝ) (n:KNUnitDirection),|r|<δ→
      let x:=(r,n.val)
      let V₀:V:=((C,-ε),0)
      (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j)∧
      0<P.mpSignedCollarDenominator i x∧
      P.mpActualSignedNativeMetric i ε x V₀ V₀<0∧
      P.mpActualSignedNativeMetric i ε x V₀ ((1,0),0)<0∧
      0<P.mpActualSignedRadialKernelCoefficient i ε C x := by
  let _ : CompactSpace KNUnitDirection:=kn_actual_unit_direction_true_compact_space
  let b:=fun n:KNUnitDirection=>|P.actualMPRegularSignedFactor i 0 n.val|
  have Bc : Continuous b := continuous_iff_continuousAt.mpr (fun (n:KNUnitDirection)=>by
    have N (j:Fin k) (J:j≠i):P.actualMPBlowupPosition i 0 n.val≠P.center j := by
      intro h
      have E : P.center i=P.center j := by simpa [actualMPBlowupPosition] using h
      exact J (P.distinct E).symm
    have cb : ContinuousAt (fun n:KNUnitDirection=>((0:ℝ),n.val)) n :=
      continuousAt_const.prodMk continuous_subtype_val.continuousAt
    have A : ContinuousAt (fun y:ℝ×Spatial=>P.actualMPRegularSignedFactor i y.1 y.2) (0,n.val) :=
      (P.actualMPRegularSignedFactor_analyticAt i (0,n.val) N).continuousAt
    exact (A.comp (f:=fun n:KNUnitDirection=>((0:ℝ),n.val)) cb).abs)
  obtain ⟨M,hM⟩:=(isCompact_range Bc).bddAbove
  let C:=2*P.mass i*max 0 M+2
  have C0 : 0<C := by
    dsimp only [C]
    have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (P.mass_pos i).le) (le_max_left 0 M)
    linarith only [h]
  have Cmax (n:KNUnitDirection):2*P.mass i*b n+1<C := by
    have p : b n≤max 0 M := (hM ⟨n,rfl⟩).trans (le_max_right _ _)
    have m := mul_le_mul_of_nonneg_left p (mul_nonneg (by norm_num : 0≤(2:ℝ)) (P.mass_pos i).le)
    unfold C
    linarith only [m]
  let W:V:=((C,-ε),0)
  let O:Set (ℝ×Spatial):={x|
    (∀j:Fin k,j≠i→P.actualMPBlowupPosition i x.1 x.2≠P.center j)∧
    0<P.mpSignedCollarDenominator i x∧
    P.mpActualSignedNativeMetric i ε x W W<0∧
    P.mpActualSignedNativeMetric i ε x W ((1,0),0)<0∧
    0<P.mpActualSignedRadialKernelCoefficient i ε C x}
  have p (n:KNUnitDirection):(0,n.val)∈O := by
    have B:=P.mp_actual_original_signed_root_both_clock_signs_are_strict i C n.val (Cmax n)
    have R:=P.mp_actual_original_signed_root_observer_and_clock_norms_exact i ε C eps n.val
    have ⟨T,K,D,_⟩:=P.mpSignedCollar_real_horizon_coefficients i ε n.val (P.mass_pos i).ne'
    refine ⟨?_,?_,R.1.trans_lt B.1,R.2.2.trans_lt (by norm_num),?_⟩
    · intro j J H
      have E:P.center i=P.center j:=by simpa [actualMPBlowupPosition] using H
      exact J (P.distinct E).symm
    · simpa [mpSignedCollarDenominator,mpCollarRegular] using P.mass_pos i
    · unfold mpActualSignedRadialKernelCoefficient
      rw [T,K,D]
      have a : 0<2*C+4*P.mass i*P.actualMPRegularSignedFactor i 0 n.val:=by
        have B₂:=B.2
        change -2*C-4*P.mass i*P.actualMPRegularSignedFactor i 0 n.val<0 at B₂
        linarith only [B₂]
      have q : 2 * ε * (ε*C) = 2*C := by
        calc
          _ = 2 * ε^2 * C := by ring
          _ = _ := by rw [eps,mul_one]
      rw [zero_mul,zero_add,q]
      exact a
  have o : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro x X
    have A := P.mp_actual_signed_all_metric_potential_weighted_angular_analyticAt i ε x X.2.1.ne' X.1
    have f : Continuous (fun y:ℝ×Spatial=>P.actualMPBlowupPosition i y.1 y.2) := by
      unfold actualMPBlowupPosition
      exact continuous_const.add (continuous_fst.smul continuous_snd)
    have h (j:Fin k): ∀ᶠ y in 𝓝 x,j≠i→P.actualMPBlowupPosition i y.1 y.2≠P.center j := by
      by_cases J:j=i
      · exact Filter.Eventually.of_forall (fun _ h=>False.elim (h J))
      · exact (f.continuousAt.eventually_ne (X.1 j J)).mono fun _ h _=>h
    have den : ContinuousAt (P.mpSignedCollarDenominator i) x := by
      have B := (P.actualMPRegularSignedFactor_analyticAt i x X.1).continuousAt
      unfold mpSignedCollarDenominator mpCollarRegular
      exact (continuousAt_const.add (continuous_fst.continuousAt.mul continuousAt_const)).add
        ((continuous_fst.continuousAt.pow 2).mul B)
    have G (u v:V):ContinuousAt (fun y=>P.mpActualSignedNativeMetric i ε y u v) x := by
      unfold mpActualSignedNativeMetric mpSignedActualRadialTime
      obtain ⟨T,K,R,B,_⟩:=A
      exact (((T.continuousAt.mul continuousAt_const).mul continuousAt_const).add
        (K.continuousAt.mul continuousAt_const)).add ((R.continuousAt.mul continuousAt_const).mul
        continuousAt_const) |>.add (B.continuousAt.mul continuousAt_const)
    have K : ContinuousAt (P.mpActualSignedRadialKernelCoefficient i ε C) x := by
      unfold mpActualSignedRadialKernelCoefficient
      exact ((A.1.continuousAt.mul continuousAt_const).add
        ((continuousAt_const.mul A.2.1.continuousAt).mul continuousAt_const)).add A.2.2.1.continuousAt
    exact (Filter.eventually_all.mpr h).and ((den.eventually (Ioi_mem_nhds X.2.1)).and
      (((G W W).eventually (Iio_mem_nhds X.2.2.1)).and
       (((G W ((1,0),0)).eventually (Iio_mem_nhds X.2.2.2.1)).and
        (K.eventually (Ioi_mem_nhds X.2.2.2.2)))))
  obtain ⟨δ,d0,D⟩:=mp_actual_spherical_root_tube_neighborhood_is_one_uniform_signed_width O o p
  exact ⟨C,C0,δ,d0,D⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_uniform_signed_radius_clock_observer_and_same_T
