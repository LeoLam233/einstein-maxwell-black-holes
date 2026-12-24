import integration_tod3.RestActualOriginalCriticalMass
import integration_tod3.RestActualQuantitativePhysicalLog
import integration_tod3.RestActualTwistFarPhysicalRate

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 RestNewton
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

theorem rest_actual_near_flat_inverse_and_volume_are_uniform :
    ∃ δ>0,∃ K≥0,
    ∀ G∈closedBall originalRestFlatMetric δ,
      (G.det<0) ∧ (∀ a b : Ix4,|(G⁻¹) a b|≤K) ∧ Real.sqrt (-G.det)≤K := by
  let a (i : Sum (Ix4×Ix4) Unit) (G : RestMetricMatrix) :=
    Sum.elim (fun ab=>(G⁻¹) ab.1 ab.2) (fun _=>Real.sqrt (-G.det)) i
  have ca (i : Sum (Ix4×Ix4) Unit) : ContDiffOn ℝ ∞ (a i) restTimelikeCoefficientDomain := by
    cases i with
    | inl ab => exact restTimelike_inverse_entry_smooth ab.1 ab.2
    | inr _ => exact restTimelike_volume_smooth
  have eta : originalRestFlatMetric∈restTimelikeCoefficientDomain := by
    rw [←rest_actual_eta_equals_original_flat]
    exact rest_actual_eta_is_timelike
  obtain ⟨δ,δ0,K,K0,D,S,_⟩ := rest_actual_finite_smooth_coefficients_uniform _ restTimelikeCoefficientDomain_open a ca _ eta
  exact ⟨δ,δ0,K,K0,fun G h=>⟨(D h).1,fun i j=>S (.inl (i,j)) G h,
    (le_abs_self _).trans (S (.inr ()) G h)⟩⟩

theorem rest_actual_critical_native_state_has_common_pure_C1
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) :
    ∃ A≥0,∀ x : SpaceModel,max (2*L.radius) 1<‖x‖→∀ k,
      |C.state τ k x|≤A/‖x‖ ∧ ∀ i : Ix3,|graphDir (endUnitAxis i) (C.state τ k) x|≤A/‖x‖^2 := by
  let A := ∑ k,L.initialPrice k
  have a0 (k : RestPhysicalComponent) : 0≤L.initialPrice k := (L.initial k).2.1
  have aK (k : RestPhysicalComponent) : L.initialPrice k≤A :=
    Finset.single_le_sum (fun j _=>a0 j) (Finset.mem_univ k)
  refine ⟨A,Finset.sum_nonneg (fun j _=>a0 j),?_⟩
  intro x hx k
  have r1 : 1≤‖x‖ := ((le_max_right _ _).trans_lt hx).le
  have r0 : 0<‖x‖ := zero_lt_one.trans_le r1
  obtain ⟨_,_,_,H,D⟩ := L.initial k
  obtain ⟨E,J⟩ := rest_actual_filled_tail_same_zeroth_first L.radius L.radius_pos
    (C.state τ k) x ((le_max_left _ _).trans_lt hx)
  refine ⟨?_,fun i=>?_⟩
  · specialize H x r1
    rw [E,Real.rpow_neg_one,←div_eq_mul_inv] at H
    exact H.trans (div_le_div_of_nonneg_right (aK k) r0.le)
  · specialize D x r1 i
    rw [J i,show (-1-1:ℝ)= -(↑(2:ℕ):ℝ) by norm_num,
      Real.rpow_neg r0.le,Real.rpow_natCast,←div_eq_mul_inv] at D
    exact D.trans (div_le_div_of_nonneg_right (aK k) (sq_nonneg _))

theorem rest_actual_same_end_corrected_twist_d_log
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R≥1,∃ K≥0,∀ x : SpaceModel,R<‖x‖→∀ i : Ix3,
      |restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation
        (restTimeWrittenSlice τ x) i.succ|≤K*((1+Real.log ‖x‖)/‖x‖^3) := by
  obtain ⟨A,A0,P⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨B,B0,H⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  obtain ⟨δ,δ0,K,K0,Box⟩ := rest_actual_near_flat_inverse_and_volume_are_uniform
  have iso := (rest_actual_harmonic_critical_coefficient_is_isotropic L tail).1
  let R := max (max (2*L.radius) 2) (max S (A/δ))
  have R1 : 1≤R := (show (1:ℝ)≤2 by norm_num).trans ((le_max_right _ _).trans (le_max_left _ _))
  let All := K*(2*B+32*(16*K*A)*(K+1)*A)+4*A^2
  have All0 : 0≤All := by unfold All; positivity
  refine ⟨R,R1,All,All0,?_⟩
  intro x hx i
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let G := C.metric z
  have hxL : max (2*L.radius) 2<r := (le_max_left _ _).trans_lt hx
  have hxP : max (2*L.radius) 1<r :=
    (max_le_max (le_refl _) (show (1:ℝ)≤2 by norm_num)).trans_lt hxL
  have r1 : 1≤r := R1.trans hx.le
  have r0 : 0<r := zero_lt_one.trans_le r1
  have hz : z∈V := tail x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)
  have hA : A/r≤δ := by
    apply (div_le_iff₀ r0).mpr
    have h : A/δ≤r := ((le_max_right _ _).trans (le_max_right _ _)).trans hx.le
    linarith only [(div_le_iff₀ δ0).mp h]
  have Gsmall : G∈closedBall originalRestFlatMetric δ := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    refine ((Matrix.norm_le_iff (div_nonneg A0 r0.le)).mpr ?_).trans hA
    intro a b
    rw [Real.norm_eq_abs,Matrix.sub_apply]
    exact (P x hxP (Sum.inl (a,b))).1
  obtain ⟨hd,hInv,hR⟩ := Box G Gsmall
  have Q (a b : Ix4) : |restWrittenMetricInv C.metric z a b-originalRestFlatMetric a b|≤(16*K*A)/r :=
    (rest_actual_inverse_flat_defect_slot_price C.metric z K (A/r)
      (isUnit_iff_ne_zero.mpr hd.ne) hInv (fun a b=>(P x hxP (Sum.inl (a,b))).1) a b).trans_eq (by ring)
  have D (j : Ix4) (a b : Ix4) : |restWrittenMetricFirst C.metric z j a b|≤A/r^2 := by
    refine Fin.cases ?_ (fun m=>?_) j
    · rw [C.stationaryMetric z hz a b,abs_zero]
      positivity
    · have E := rest_actual_stationary_spatial_jet_same_state C τ x hz (m,Sum.inl (a,b))
      change restWrittenMetricFirst C.metric z m.succ a b=
        graphDir (endUnitAxis m) (C.state τ (Sum.inl (a,b))) x at E
      rw [E]
      exact (P x hxP (Sum.inl (a,b))).2 m
  have dS (a b : Ix3) : |restWrittenMetricFirst C.metric z a.succ 0 b.succ|≤B*((1+Real.log r)/r^3) := by
    have E := rest_actual_stationary_spatial_jet_same_state C τ x hz (a,Sum.inl (0,b.succ))
    change restWrittenMetricFirst C.metric z a.succ 0 b.succ=
      graphDir (endUnitAxis a) (C.state τ (Sum.inl (0,b.succ))) x at E
    rw [E]
    have J := (H x hxL (Sum.inl (0,b.succ))).2 a
    dsimp only at J
    have Z : actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ (Sum.inl (0,b.succ))))=0 :=
      (iso b).1
    rw [Z,zero_mul,zero_mul,add_zero] at J
    exact J
  have e (m : Bool) : |C.potential m z|≤A/r := (P x hxP (Sum.inr m)).1
  have j (m : Bool) : |chartPartial (C.potential m) z i.succ|≤A/r^2 := by
    have E := rest_actual_stationary_spatial_jet_same_state C τ x hz (i,Sum.inr m)
    cases m <;> exact (le_of_eq (congrArg abs E)).trans ((P x hxP _).2 i)
  exact rest_actual_written_twist_differential_log_price C.metric C.electric C.magnetic z
    C.orientation r K (16*K*A) A B K A C.sign r1 K0 (by positivity) A0 B0 K0 A0
    hInv Q (fun a b=>D a 0 b) dS hR (e false) (e true) i (j false) (j true)

#print axioms rest_actual_near_flat_inverse_and_volume_are_uniform
#print axioms rest_actual_critical_native_state_has_common_pure_C1
#print axioms rest_actual_same_end_corrected_twist_d_log
end
end EMClassification.Tod3.RestHarmonic