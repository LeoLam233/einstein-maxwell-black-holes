import C30RTod5TheActualOriginalStationaryRoomSuppliesItsOwnInverseFourColumnR6
import C30RTod5OriginalHarmonicReceiptWithItsTrueMatchedClock
import TOD4_STATIONARY_CORE_ACTUAL_AFFINE_TIME_MOVES_ORIGINAL_NULL_TEMPORALITY_R3
import integration_tod3.SpinActualPositiveOrthonormalFrame
import TOD4_GRAPH_ACTUAL_ADAPTED_SYMBOL_INDUCED_INVERSE_R4

namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 0 in
/-- The actual temporal clock of the real matched stationary product
pays the negative inverse time-time slot of the ORIGINAL metric
on every untouched filling room. This uses its original strict
future-causal differential, not that T is timelike and not a
separately supplied metric inverse or lapse. -/
theorem c30rTod5_the_matched_original_temporal_clock_produces_its_own_negative_inverse_time_slot_before_any_maximal_section
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (t : M→ℝ) (tS : ContMDiffOn STModel RModel ∞ t H.outside)
    (tR : ∀ a q,t (D.product (a,q)).val=a)
    (tP : ∀ (q : H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<actualStationaryRealTangent (mfderiv STModel RModel t q.val v))
    (p : C30RBase H) (z : SpaceTimeModel) (Z : c30rInsideSource H p z) :
    ((c30rSourceMetric D p z)⁻¹) 0 0<0 ∧
      ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric (c30rSourceMetric D p z)) v := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  let f := c30rSourceRoom D p
  let G := c30rSourceMetric D p
  let h := actualFillingAdaptedSpatialMetric (G z)
  let A := actualAxisRepack
  let q : H.actualOutsideOpen := D.product ((A z).1,(extChartAt CutModel p).symm (A z).2)
  have Qf : f z=q.val := rfl
  obtain ⟨J,Jr⟩ := c30rTod5_actual_untouched_stationary_room_pays_its_own_all_four_tangent_columns_without_any_graph D p z Z
  have G₁ : c30rGSharpFromOriginal D Q p 1 z=G z := by
    ext i j
    rw [c30rEveryChartReadsSameSharpGlobalTensor D Q p 1 z Z i j,c30rSharpIdentityAtOriginalParameter]
    rfl
  have gN : (G z).det<0 := by
    have N := (c30rTod5_same_raw_original_chart_receives_its_true_sharp_Lorentz_data_before_any_local_graph
      D Q p 1 (by norm_num) z Z (Or.inl rfl)).1
    rwa [G₁] at N
  have gR (u v : SpaceTimeModel) : chartB G z u v=H.g (f z) (J u) (J v) := by
    rw [c30rNativeTensorFromActualChartRows H.g G f z (fun _ _=>rfl),←Jr]
    rfl
  have clock : t∘f=(axisRead 0 : SpaceTimeModel→ℝ) := by
    funext y
    change t (D.product ((A y).1,(extChartAt CutModel p).symm (A y).2)).val=(axisRead 0) y
    rw [tR]
    rfl
  have tD : MDifferentiableAt STModel RModel t (f z) :=
    ((tS.contMDiffAt (H.actualOutside_isOpen.mem_nhds q.property)).mdifferentiableAt (by simp))
  have dt (u : SpaceTimeModel) : mfderiv STModel RModel t (f z) (J u)=u 0 := by
    have e := mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=RModel) z tD
      ((c30rSourceRoomSmooth D p z Z).mdifferentiableAt (by simp)) u
    rw [clock,(axisRead 0).hasFDerivAt.hasMFDerivAt.mfderiv,←Jr] at e
    exact e.symm
  have pos (v : Ix3→ℝ) (vn : v≠0) : 0<spinPhysicalQuadratic h v := by
    let u : SpaceTimeModel := WithLp.toLp 2 (Fin.cases 0 v)
    have u₀ : u 0=0 := rfl
    have un : u≠0 := by
      intro e
      apply vn
      funext i
      exact congrArg (fun w : SpaceTimeModel=>w i.succ) e
    let X := J u
    have Xn : X≠0 := fun e=>un (J.injective (e.trans J.map_zero.symm))
    have xF : 0<H.g (f z) X X := by
      by_contra! N
      have e : H.g (f z) X (H.timeDirection (f z))≠0 := by
        intro B
        exact (not_lt_of_ge N) (actualTimelikeOrthogonalPositive H.g H.lorentz (f z)
          (H.timeDirection (f z)) X (H.timelike_direction _) B Xn)
      have tzero : mfderiv STModel RModel t (f z) X=0 := (dt u).trans u₀
      by_cases S : H.g (f z) X (H.timeDirection (f z))<0
      · have P := tP q X ⟨N,S⟩
        change 0<actualStationaryRealTangent (mfderiv STModel RModel t (f z) X) at P
        rw [tzero] at P
        exact (lt_irrefl (0:ℝ)) P
      · have S' : 0<H.g (f z) X (H.timeDirection (f z)) :=
          lt_of_le_of_ne (le_of_not_gt S) e.symm
        have X' : FutureCausal H.g H.timeDirection (f z) (-X) := by
          constructor
          · simpa only [map_neg,_root_.neg_apply,neg_neg] using N
          · simp only [map_neg,_root_.neg_apply,neg_lt_zero]
            exact S'
        have P := tP q (-X) X'
        change 0<actualStationaryRealTangent (mfderiv STModel RModel t (f z) (-X)) at P
        rw [map_neg,tzero,neg_zero] at P
        exact (lt_irrefl (0:ℝ)) P
    have g0 : 0<chartB G z u u := (gR u u).symm ▸ xF
    have eq : chartB G z u u=spinPhysicalQuadratic h v := by
      rw [chartB_eval,Fin.sum_univ_succ]
      change (∑ j : Ix4,G z 0 j*(0*u j))+(∑ i : Ix3,∑ j : Ix4,G z i.succ j*(v i*u j))=_
      simp only [mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
      unfold spinPhysicalQuadratic
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      change G z i.succ 0*(v i*0)+(∑ j : Ix3,G z i.succ j.succ*(v i*v j))=_
      simp only [mul_zero,zero_add]
      apply Finset.sum_congr rfl
      intro j _
      change G z i.succ j.succ * (v i * v j) = G z i.succ j.succ * v i * v j
      ring
    exact eq ▸ g0
  have S (i j : Ix3) : h i j=h j i :=
    congrArg (fun B : Matrix Ix4 Ix4 ℝ=>B j.succ i.succ) (c30rSourceMetricSym D p z)
  obtain ⟨Cg,Cp⟩ := actual_spin_coframe_gram_positive h S pos
  have hd : 0<h.det := by
    rw [←Cg,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos Cp Cp
  have identity := actualFilling_adapted_spatial_det_same_pressure (G z) (isUnit_iff_ne_zero.mpr gN.ne)
  change h.det=((G z)⁻¹) 0 0*(G z).det at identity
  have pMul : 0<((G z)⁻¹) 0 0*(G z).det := identity ▸ hd
  refine ⟨?_,pos⟩
  by_contra! H0
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos H0 gN.le)) pMul

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_matched_original_temporal_clock_produces_its_own_negative_inverse_time_slot_before_any_maximal_section
