import C30RTod5TheAlreadySelectedExtremeAngularReaderPaysItsActualFixedAlphaLorentzAndCompleteMetricBudgetForAllCanonicalParametersBeforeAnyCompactFilling

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
/-- The original Killing vector has a small, but not necessarily zero, time
component in the genuine extreme fixed-alpha writer. The remaining
spatial column belongs to its true spacelike time screen. Consequently
the old f is uniformly separated from one, even when the canonical
parameter subsequently reaches zero. -/
theorem c30rTod5_the_extreme_physical_time_screen_and_its_same_small_Killing_time_leg_bound_original_f_without_a_positive_parameter_head
    (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(z T:E)(A D ε:ℝ)
    (A0:0≤A)(D0:0≤D)(ep:0≤ε)(ta:|T 0|≤ε)(tD:‖T‖≤D)
    (push:mfderiv NativeSpaceTimeModel STModel X z T=H.T (X z)):
    let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1)
    IsUnit (G z).det→(G z).transpose=G z→
    (∃L:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (L u) (L v))→
    0<graphActualClockSquare G (axisRead 0) z→
    (∀i j:Ix4,|G z i j|≤A)→
    c30rOriginalF H (X z)≤ε*(8*A*D):=by
  intro G det sym lor qP slots
  let B:=chartB G z
  let a:=T 0
  let U:=T-a • eAxis 0
  have u0:U 0=0:=by simp [U,a,eAxis]
  have leg(i:Ix4):|T i|≤D:=by
    have sq:‖T i‖^2≤∑j:Ix4,‖T j‖^2:=
      Finset.single_le_sum (fun j _=>sq_nonneg ‖T j‖) (Finset.mem_univ i)
    have col:‖T i‖≤‖T‖:=by
      rw [PiLp.norm_eq_of_L2]
      exact (Real.sqrt_sq (norm_nonneg (T i))).symm.le.trans (Real.sqrt_le_sqrt sq)
    simpa only [Real.norm_eq_abs] using col.trans tD
  have uD(i:Ix4):|U i|≤D:=by
    refine Fin.cases ?_ (fun j:Ix3=>?_) i
    · rw [u0,abs_zero];exact D0
    · simpa [U,eAxis,Ne.symm (Fin.succ_ne_zero j)] using leg j.succ
  let V:=graphActualTemporalObserver G (axisRead 0) z
  have Vunit:B V V= -1:=actualGraph_temporalObserver_unit G (axisRead 0) z det qP
  have perp:B U V=0:=by
    change chartB G z U (graphActualTemporalObserver G (axisRead 0) z)=0
    rw [c30rTod5_the_temporal_observer_of_the_actual_written_clock_pairs_with_the_full_same_clock_covector G (axisRead 0) z U det qP,
      (axisRead 0).fderiv]
    change -(U 0)/Real.sqrt (graphActualClockSquare G (axisRead 0) z)=0
    rw [u0,neg_zero,zero_div]
  obtain ⟨L,l⟩:=lor
  have screen:0≤B U U:=by
    by_contra! bad
    have n:L U≠0:=by
      intro eq
      have b:=l U U
      rw [eq] at b
      have uh:B U U=0:=by simpa [B,graphMinkowskiPair] using b
      linarith only [bad,uh]
    have x:=c30rLead14_minkowski_causal_perp_written (L U) (L V) n (by rw [←l U U];exact bad.le)
      (by rw [←l U V];exact perp)
    rw [←l V V] at x
    change 0≤B V V at x
    rw [Vunit] at x
    norm_num at x
  have row(v:E)(vD:∀i:Ix4,|v i|≤D):|B (eAxis 0) v|≤4*A*D:=by
    have r:B (eAxis 0) v=∑j:Ix4,G z 0 j*v j:=by
      change chartB G z (eAxis 0) v=_
      rw [chartB_eval,Fin.sum_univ_succ]
      simp [eAxis]
    rw [r]
    calc
      _≤∑j:Ix4,|G z 0 j*v j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_j:Ix4,A*D:=Finset.sum_le_sum (fun i _=>by
        rw [abs_mul];exact mul_le_mul (slots 0 i) (vD i) (abs_nonneg _) A0)
      _=_:=by norm_num [Ix4,Finset.sum_const,nsmul_eq_mul] <;> ring
  have sU:B U (eAxis 0)=B (eAxis 0) U:=
    c30rLead14_written_symm_of_same_matrix G z U (eAxis 0)
      (fun i j=>(congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) sym).symm)
  have bound:|a*(B (eAxis 0) T+B U (eAxis 0))|≤ε*(8*A*D):=by
    rw [abs_mul,sU]
    have sum:|B (eAxis 0) T+B (eAxis 0) U|≤8*A*D:=
      (abs_add_le _ _).trans ((add_le_add (row T leg) (row U uD)).trans_eq (by ring))
    exact mul_le_mul ta sum (abs_nonneg _) ep
  have tU:U+a • eAxis 0=T:=sub_add_cancel _ _
  have split:B T T=B U U+a*(B (eAxis 0) T+B U (eAxis 0)):=by
    calc
      B T T=B (U+a • eAxis 0) T:=congrArg (fun w:E=>B w T) tU.symm
      _=B U T+a*B (eAxis 0) T:=by simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
      _=B U U+a*(B (eAxis 0) T+B U (eAxis 0)):=by
        have v:B U T=B U U+a*B U (eAxis 0):=by
          rw [←tU,map_add,map_smul,smul_eq_mul]
        rw [v];ring
  have read:B T T=H.g (X z) (H.T (X z)) (H.T (X z)):=by
    change chartB (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 1)) z T T=_
    rw [c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent,push,c30rSharpIdentityAtOriginalParameter]
  change -H.g (X z) (H.T (X z)) (H.T (X z))≤_
  rw [←read,split]
  linarith only [screen,(neg_le_abs (a*(B (eAxis 0) T+B U (eAxis 0)))).trans bound]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_extreme_physical_time_screen_and_its_same_small_Killing_time_leg_bound_original_f_without_a_positive_parameter_head
