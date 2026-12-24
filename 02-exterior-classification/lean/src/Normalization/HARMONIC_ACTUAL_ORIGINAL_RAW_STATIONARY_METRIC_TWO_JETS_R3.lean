import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_RAW_STATIONARY_MATRIX_R2

/-! A single cut and single coefficient bound for all actual un-sheared
rest matrix entries. This is the upstream physical O₂ receipt. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1800000 in
theorem ClassificationInput.norm_original_raw_stationary_true_metric_two_jets
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃ a<0,∃p:Ix4→ℝ,∃R≥max H.R 1,∃K>0,
      ∀x:E,R<‖x‖→∀i j:Ix4,
      NormWeightedCartesianJet (fun y=>H.normOriginalRawStationaryMetricAt y i j)
        (normOriginalRawStationaryFlatMatrix a (fun i=>p i.succ) i j)
        x (K*‖x‖^(-H.selectedEnd.exponent)) (K*‖x‖^(-1-H.selectedEnd.exponent))
        (K*‖x‖^(-2-H.selectedEnd.exponent)) := by
  obtain ⟨R,r,C,C0,p,_,_,P⟩ := H.norm_original_Killing_full_same_limit_O2
  obtain ⟨L,_,L0⟩ := H.norm_original_Killing_rows_are_C2
  obtain ⟨S,_,B,B0,Q⟩ := H.norm_original_actual_lapse_square_derivative_weights
  obtain ⟨T,_,J,J0,G⟩ := H.norm_actual_normalized_spatial_O2 H.selectedEnd.exponent le_rfl
    (ContinuousLinearMap.id ℝ E) (fun _ _=>rfl)
  have pRate (x:E) (X:R+1≤‖x‖) : ‖H.normOriginalGlobalKillingRows x‖≤C ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤C*‖x‖^(-H.selectedEnd.exponent) := by
    have X' : R<‖x‖ := by linarith only [X]
    have w0 := mul_nonneg C0.le (Real.rpow_nonneg (norm_nonneg x) (-H.selectedEnd.exponent))
    refine ⟨(pi_norm_le_iff_of_nonneg C0.le).mpr ?_,(pi_norm_le_iff_of_nonneg w0).mpr ?_⟩
    · intro i;simpa only [Real.norm_eq_abs] using ((P x X').1 i).1
    · intro i;simpa only [Pi.sub_apply,Real.norm_eq_abs] using ((P x X').1 i).2
  obtain ⟨U,_,A,A0,V⟩ := H.norm_original_actual_stationary_square_rate p (R+1) C C0 pRate
  let a:= -(p 0)^2+∑i:Ix3,(p i.succ)^2
  have a0 : a<0 := H.norm_original_selected_stationary_square_limit_negative_for_any_price a A U V
  let R':=max (max R L) (max S (max T U))
  let K:=C+B+J+A
  have HK : 0<K := by unfold K;positivity
  have CR : C≤K := by unfold K;linarith only [B0.le,J0.le,A0.le]
  have BR : B≤K := by unfold K;linarith only [C0.le,J0.le,A0.le]
  have JR : J≤K := by unfold K;linarith only [C0.le,B0.le,A0.le]
  have AR : A≤K := by unfold K;linarith only [C0.le,B0.le,J0.le]
  refine ⟨a,a0,p,R',r.trans ((le_max_left R L).trans (le_max_left _ _)),K,HK,?_⟩
  intro y Y
  have Yr : R<‖y‖ := ((le_max_left R L).trans (le_max_left _ _)).trans_lt Y
  have Yl : L<‖y‖ := ((le_max_right R L).trans (le_max_left _ _)).trans_lt Y
  have Ys : S<‖y‖ := ((le_max_left S (max T U)).trans (le_max_right _ _)).trans_lt Y
  have Yt : T<‖y‖ := (((le_max_left T U).trans (le_max_right S _)).trans (le_max_right _ _)).trans_lt Y
  have Yu : U<‖y‖ := (((le_max_right T U).trans (le_max_right S _)).trans (le_max_right _ _)).trans_lt Y
  let w:=fun q:ℝ=>‖y‖^q
  have Vp (d q:ℝ) (dK:d≤K) : d*w q≤K*w q := mul_le_mul_of_nonneg_right dK (Real.rpow_nonneg (norm_nonneg _) _)
  have Bp (i:Ix3) :
      NormWeightedCartesianJet (fun z=>H.normOriginalGlobalKillingRows z i.succ) (p i.succ)
        y (K*w (-H.selectedEnd.exponent)) (K*w (-1-H.selectedEnd.exponent)) (K*w (-2-H.selectedEnd.exponent)) :=
    ⟨L0 y Yl i.succ,((P y Yr).1 i.succ).2.trans (Vp _ _ CR),
      fun j=>((P y Yr).2.1 i.succ j).trans (Vp _ _ CR),
      fun j k=>((P y Yr).2.2 i.succ j k).trans (Vp _ _ CR)⟩
  have Sp (i j:Ix3) :
      NormWeightedCartesianJet (fun z=>H.endMetric z i j) (if i=j then 1 else 0)
        y (K*w (-H.selectedEnd.exponent)) (K*w (-1-H.selectedEnd.exponent)) (K*w (-2-H.selectedEnd.exponent)) := by
    have h := G y Yt i j
    simp_rw [H.norm_original_ID_normalized_spatial_reads_same_cut] at h
    exact ⟨h.reg,h.value.trans (Vp _ _ JR),fun k=>(h.first k).trans (Vp _ _ JR),
      fun k l=>(h.second k l).trans (Vp _ _ JR)⟩
  have Zp : NormWeightedCartesianJet (fun z=>H.normOriginalActualStationarySquare z) a
        y (K*w (-H.selectedEnd.exponent)) (K*w (-1-H.selectedEnd.exponent)) (K*w (-2-H.selectedEnd.exponent)) := by
    obtain ⟨q,_,q1,q2⟩ := Q y Ys
    have temp : NormWeightedCartesianJet H.normOriginalActualLapseSquare (-a) y
        (A*w (-H.selectedEnd.exponent)) (B*w (-1-H.selectedEnd.exponent)) (B*w (-2-H.selectedEnd.exponent)) := by
      refine ⟨q,?_,q1,q2⟩
      change |(-H.normOriginalActualStationarySquare y)-(-a)|≤_
      rw [show -H.normOriginalActualStationarySquare y-(-a)= -(H.normOriginalActualStationarySquare y-a) by ring,abs_neg]
      exact V y Yu
    have T := norm_weighted_cartesianJet_scale (-1) _ _ y _ _ _ temp
    have D : (fun z=>(-1:ℝ)*H.normOriginalActualLapseSquare z)=H.normOriginalActualStationarySquare := by
      funext z;change (-1:ℝ)*(-H.normOriginalActualStationarySquare z)=_;ring
    rw [D] at T
    norm_num at T
    exact ⟨T.reg,T.value.trans (Vp _ _ AR),fun j=>(T.first j).trans (Vp _ _ BR),
      fun j k=>(T.second j k).trans (Vp _ _ BR)⟩
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i
  · exact Fin.cases Zp Bp j
  · exact Fin.cases (Bp i) (Sp i) j

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_raw_stationary_true_metric_two_jets

