import TOD2_REALIZATION_KN_ACTUAL_RADIAL_PATH_EITHER_TRUE_ENDPOINT_R6
import TOD2_REALIZATION_KN_ACTUAL_BL_CURVE_DIFF_DETECTS_NATIVE_FIVE_SLOTS
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OBSERVER_JOINT_SMOOTH_R8

/-! Produce the actual differentiable timelike piece in the
unchanged native exterior. The curve does not leave the model
outside its closed parameter interval, and its future velocity
is checked against the same genuine BL observer. -/
namespace EMClassification.KNConverse
open Set Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel

theorem kn_actual_same_BL_observer_slot_read_without_extra_premise
    (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀x:KNExteriorCarrier P,knActualNativeBLVelocity P x (knActualNativeBLObserver P x)=
      knActualBLObserverSlots P x.2.1.val x.2.2.val := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∀x:KNExteriorCarrier P,_
  intro x
  have O : ContMDiff RModel STModel ∞ (knActualBLObserverCurve P x) :=
    (kn_actual_native_observer_curve_jointly_smooth P).comp (contMDiff_id.prodMk contMDiff_const)
  exact kn_actual_manifold_BL_observer_has_its_own_true_slots P x
    (O.contMDiffAt.mdifferentiableAt (by simp)) (fun i=>
      (kn_actual_native_observations_smooth_in_published_atlas P i).contMDiffAt.mdifferentiableAt (by simp))

theorem kn_actual_original_BL_true_radial_path_has_future_timelike_piece
    (P:Parameters) (r₀ r₁ a τ:ℝ) (r0:outer P<r₀) (r1:outer P<r₁)
    (n₀:KNUnitDirection) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P) := actualLinearReceivingChartedSpace knProductToPublishedModel
    ∃ (f:ℝ→KNExteriorCarrier P),
      (f 0).2.1.val=r₀ ∧ (f 1).2.1.val=r₁ ∧
      (f a).1=τ ∧ (f a).2.2=n₀ ∧
      TimelikePiece (knActualNativeBLMetric P) (knActualNativeBLObserver P) (f 0) (f 1) := by
  let X:=KNExteriorCarrier P
  let _ : ChartedSpace KNFourProductModel X := knActualExteriorProductCharts P
  let _ : ChartedSpace E X := actualLinearReceivingChartedSpace knProductToPublishedModel
  change ∃(f:ℝ→X),_
  obtain ⟨C,C0,n,Cn,nA,path⟩:=kn_actual_two_way_radial_model_path_anchored_at_either_end P r₀ r₁ a r0 r1 n₀
  let cut:=fun t:ℝ=>max 0 (min 1 t)
  let R:=fun t:ℝ=>r₀+t*(r₁-r₀)
  have ci (t:ℝ) : cut t∈Icc (0:ℝ) 1:=⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have ce (t:ℝ) (A:t∈Icc (0:ℝ) 1) : cut t=t:=by
    unfold cut
    rw [min_eq_right A.2,max_eq_right A.1]
  let r:=fun t:ℝ=>R (cut t)
  let T:=fun t:ℝ=>τ+(t-a)*C
  have R0 (t:ℝ) : outer P<r t:=(path (cut t) (ci t)).1
  let f:ℝ→X:=fun t=>(T t,⟨r t,R0 t⟩,n t)
  have Ct : Continuous T:=by unfold T;fun_prop
  have Cr : Continuous r:=by unfold r R cut;fun_prop
  have Cf : Continuous f := Ct.prodMk ((Cr.subtype_mk R0).prodMk Cn)
  refine ⟨f,?_,?_,?_,nA,?_⟩
  · change R (cut 0)=r₀
    rw [ce 0 ⟨le_rfl,zero_le_one⟩]
    simp [R]
  · change R (cut 1)=r₁
    rw [ce 1 ⟨zero_le_one,le_rfl⟩]
    simp [R]
  · change T a=τ
    simp [T]
  · refine ⟨f,rfl,rfl,Cf.continuousOn,?_⟩
    intro s S
    have I : s∈Icc (0:ℝ) 1:=⟨S.1.le,S.2.le⟩
    have idD : HasDerivAt (fun t:ℝ=>t) 1 s := hasDerivAt_id s
    have TD : HasDerivAt T C s := by
      have H : HasDerivAt (fun t:ℝ=>(t-a)*C) C s := by
        simpa only [one_mul] using (idD.sub_const a).mul_const C
      refine (H.add_const τ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>?_ )
      exact add_comm _ _
    have RD : HasDerivAt r (r₁-r₀) s := by
      have H : HasDerivAt R (r₁-r₀) s := by
        have H₀ : HasDerivAt (fun t:ℝ=>t*(r₁-r₀)) (r₁-r₀) s := by
          simpa only [one_mul] using idD.mul_const (r₁-r₀)
        refine (H₀.add_const r₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>?_ )
        exact add_comm _ _
      apply H.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds S.1 S.2] with t V
      change R (cut t)=R t
      rw [ce t ⟨V.1.le,V.2.le⟩]
    let w:=C*horizonShift P (r s) (actualAxisSquare (n s).val)
    let v:KNModelVelocity:=((C,r₁-r₀),fun i=>w*actualAxisTangent (n s).val i)
    have h : ∀i:Fin 5,HasDerivAt (knExteriorGenuineObservations P i∘f)
        (knActualNativeObservable v.1.1 v.1.2 v.2 i) s := by
      intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
      · exact TD
      · exact RD
      · have K := (path s I).2.1 k
        change HasDerivAt (fun t=>(n t).val k) (w*actualAxisTangent (n s).val k) s
        have A : r s=R s:=congrArg R (ce s I)
        unfold w
        simpa only [A,R] using K
    obtain ⟨d,V⟩:=kn_actual_native_curve_velocity_is_given_by_exact_five_observed_derivatives P f s
      Cf.continuousAt v h
    refine ⟨d,?_⟩
    have rad : r s=R s:=congrArg R (ce s I)
    have NN : actualSphereSquare (n s).val=1 := by
      have N:= (n s).property
      unfold spatialDot at N
      rw [Fin.sum_univ_three] at N
      simpa only [actualSphereSquare,pow_two] using N
    have TT : knActualNativeBLMetric P (f s) (velocity f s) (velocity f s)<0 := by
      rw [kn_actual_BL_metric_true_native_square]
      change actualKNAmbientSphereSquare P (r s) _ _ (n s).val _<0
      rw [V]
      simpa only [v,w,rad,R] using (path s I).2.2
    have obs := kn_actual_same_BL_observer_slot_read_without_extra_premise P (f s)
    have Pp : knActualNativeBLMetric P (f s) (velocity f s) (knActualNativeBLObserver P (f s))<0 := by
      change knActualWholeSphereExteriorBilinear (radialA P (r s)) P.spin (radialDelta P (r s))
        (n s).val (knActualNativeBLVelocity P (f s) (velocity f s))
        (knActualNativeBLVelocity P (f s) (knActualNativeBLObserver P (f s)))<0
      rw [V,obs]
      obtain ⟨Z,hZ⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P (r s) (n s).val v NN (R0 s)
      rw [hZ]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Z) C0
    exact ⟨TT,Pp⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_BL_observer_slot_read_without_extra_premise
#print axioms EMClassification.KNConverse.kn_actual_original_BL_true_radial_path_has_future_timelike_piece
