import C30RSeatSpin.OriginalPhysicalTheActualScaledStationaryNormAndItsThreeMarkedADMPotentialsGiveTheSameCompactErnstInputBodyR2
import integration_tod3.RestActualNativeSpacetimeTensorPull

/-! The corotating scaled generator has one small signed time leg and
its unchanged angular launch velocity. Contract the actual original
metric with this generator before taking the horizon limit. The
stationary norm and the other three ADM potentials thus retain the same
original event and the same ADM time scale. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic ChartCovariance StationaryRicci Recovery
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

private theorem written_metric_slot_cost (B : Cov2) (x v w : E) (A : ℝ) (A₀ : 0≤A)
    (h : ∀i j : Ix4,|B x i j|≤A) : |chartB B x v w|≤16*A*‖v‖*‖w‖ := by
  rw [chartB_eval,←Real.norm_eq_abs]
  have one (i j : Ix4) : ‖B x i j*(v i*w j)‖≤A*(‖v‖*‖w‖) := by
    simp only [norm_mul,Real.norm_eq_abs]
    have vi : |v i|≤‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v i
    have wj : |w j|≤‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) w j
    exact mul_le_mul (h i j) (mul_le_mul vi wj (abs_nonneg _) (norm_nonneg _)) (by positivity) A₀
  have row (i : Ix4) : ‖∑j:Ix4,B x i j*(v i*w j)‖≤4*(A*(‖v‖*‖w‖)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>one i j)).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>row i)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns
    (write : E→M) (B : MetricField M) (x v w : E) :
    let J : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel write x
    chartB (restMassActualNativeSpacetimeTensorPull write B) x v w=B (write x) (J v) (J w) := by
  intro J
  let K : ChartBilinear := B (write x)
  change chartB (restMassActualNativeSpacetimeTensorPull write B) x v w=K (J v) (J w)
  conv_rhs => rw [←sum_smul_eAxis v,←sum_smul_eAxis w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,chartB_eval]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change K (J (eAxis i)) (J (eAxis j))*(v i*w j)=_
  ring

theorem the_same_true_scaled_event_metric_and_its_exact_small_time_leg_pay_the_uniform_ADM_stationary_square_to_the_actual_angular_model
    (D : RestActualOriginalPhysicalEndReceipt H τ) (W : Set E)
    (write : ℝ→E→M) (G₀ : Cov2) (Tε : ℝ→E→E) (Y : E→E)
    (κ B C δ : ℝ) (B₀ : 0≤B) (C₀ : 0≤C) (δ₀ : 0<δ) :
    let f := fun ε z=> -(D.a⁻¹^2*H.g (write ε z) (H.T (write ε z)) (H.T (write ε z)))
    let fH := fun z=> -(D.a⁻¹^2*chartB G₀ z (Y z) (Y z))
    (∀z∈W,‖Y z‖≤B ∧ (∀i j : Ix4,|G₀ z i j|≤B) ∧ 0≤chartB G₀ z (Y z) (Y z)) →
    (∀ε∈Ioo (0:ℝ) δ,∀z∈W, (mfderiv NativeSpaceTimeModel STModel (write ε) z) (Tε ε z)=H.T (write ε z) ∧
      Tε ε z-Y z=(ε*κ) • eAxis 0 ∧
      ∀i j : Ix4,|restMassActualNativeSpacetimeTensorPull (write ε) H.g z i j-G₀ z i j|≤C*ε) →
    ∃ A L η : ℝ,0≤A ∧ 0≤L ∧ 0<η ∧ η≤δ ∧
      (∀z∈W,fH z≤0 ∧ |fH z|≤A) ∧
      ∀ε∈Ioo (0:ℝ) η,∀z∈W,|f ε z-fH z|≤L*ε := by
  intro f fH base move
  let a := D.a⁻¹
  let N := B+‖κ • eAxis (0:Ix4)‖
  let A := a^2*(16*B*N^2)
  let L := a^2*(16*(C+2*B)*N^2)
  let η := min 1 δ
  have N₀ : 0≤N := by unfold N;positivity
  have BN : B≤N := le_add_of_nonneg_right (norm_nonneg _)
  have K := le_add_of_nonneg_left B₀ (a:=‖κ • eAxis (0:Ix4)‖)
  refine ⟨A,L,η,by unfold A;positivity,by unfold L;positivity,lt_min zero_lt_one δ₀,min_le_right _ _,?_,?_⟩
  · intro z hz
    obtain ⟨yn,g,scr⟩ := base z hz
    have c := written_metric_slot_cost G₀ z (Y z) (Y z) B B₀ g
    have cn : |chartB G₀ z (Y z) (Y z)|≤16*B*N^2 := by
      exact (c.trans (mul_le_mul (mul_le_mul_of_nonneg_left (yn.trans BN) (by positivity)) (yn.trans BN)
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    change -(a^2*chartB G₀ z (Y z) (Y z))≤0 ∧ |-(a^2*chartB G₀ z (Y z) (Y z))|≤A
    refine ⟨neg_nonpos.mpr (mul_nonneg (sq_nonneg _) scr),?_⟩
    rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left cn (sq_nonneg _)
  · intro ε he z hz
    obtain ⟨yB,g0,h0⟩ := base z hz
    have heδ : ε∈Ioo (0:ℝ) δ := ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
    have ep : 0≤ε := he.1.le
    have e1 : ε≤1 := he.2.le.trans (min_le_left _ _)
    obtain ⟨gen,small,row⟩ := move ε heδ z hz
    let t := Tε ε z
    let y := Y z
    let G := restMassActualNativeSpacetimeTensorPull (write ε) H.g
    let DG : Cov2 := fun x i j=>G x i j-G₀ x i j
    have dt : ‖t-y‖=ε*‖κ • eAxis (0:Ix4)‖ := by
      change ‖Tε ε z-Y z‖=_
      rw [small,←smul_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ep]
    have tb : ‖t‖≤N := by
      calc
        _=‖(t-y)+y‖ := by rw [sub_add_cancel]
        _≤‖t-y‖+‖y‖ := norm_add_le _ _
        _≤‖κ • eAxis (0:Ix4)‖+B := by
          rw [dt]
          exact add_le_add ((mul_le_mul_of_nonneg_right e1 (norm_nonneg _)).trans_eq (one_mul _)) yB
        _=_ := by unfold N;ring
    have yb : ‖y‖≤N := yB.trans BN
    have db : ‖t-y‖≤N*ε := by
      rw [dt,mul_comm N ε]
      exact mul_le_mul_of_nonneg_left K ep
    have written : chartB G z t t=H.g (write ε z) (H.T (write ε z)) (H.T (write ε z)) := by
      let J : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel (write ε) z
      have th : J t=H.T (write ε z) := gen
      have h := the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns (write ε) H.g z t t
      change chartB G z t t=H.g (write ε z) (J t) (J t) at h
      rw [th] at h
      exact h
    have metric_change : chartB G z t t-chartB G₀ z t t=chartB DG z t t := by
      rw [chartB_eval G z t t,chartB_eval G₀ z t t,chartB_eval DG z t t]
      simp only [DG,sub_mul,Finset.sum_sub_distrib]
    have leg_change : chartB G₀ z t t-chartB G₀ z y y =
        chartB G₀ z (t-y) t+chartB G₀ z y (t-y) := by
      simp only [map_sub,_root_.sub_apply]
      ring
    have a₁ : |chartB DG z t t|≤16*C*N^2*ε := by
      have p := written_metric_slot_cost DG z t t (C*ε) (mul_nonneg C₀ ep) row
      exact (p.trans (mul_le_mul (mul_le_mul_of_nonneg_left tb (by positivity)) tb (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have a₂ : |chartB G₀ z (t-y) t|≤16*B*N^2*ε := by
      have p := written_metric_slot_cost G₀ z (t-y) t B B₀ g0
      exact (p.trans (mul_le_mul (mul_le_mul_of_nonneg_left db (by positivity)) tb (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have a₃ : |chartB G₀ z y (t-y)|≤16*B*N^2*ε := by
      have p := written_metric_slot_cost G₀ z y (t-y) B B₀ g0
      exact (p.trans (mul_le_mul (mul_le_mul_of_nonneg_left yb (by positivity)) db (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have dif : |chartB G z t t-chartB G₀ z y y|≤16*(C+2*B)*N^2*ε := by
      rw [show chartB G z t t-chartB G₀ z y y=
        (chartB G z t t-chartB G₀ z t t)+(chartB G₀ z t t-chartB G₀ z y y) by ring,
        metric_change,leg_change]
      exact ((abs_add_le _ _).trans (add_le_add a₁ ((abs_add_le _ _).trans (add_le_add a₂ a₃)))).trans_eq (by ring)
    change |-(a^2*H.g (write ε z) (H.T (write ε z)) (H.T (write ε z)))- -(a^2*chartB G₀ z y y)|≤_
    rw [←written,show -(a^2*chartB G z t t)- -(a^2*chartB G₀ z y y)=
      -(a^2*(chartB G z t t-chartB G₀ z y y)) by ring,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left dif (sq_nonneg _)).trans_eq (by unfold L;ring)

#print axioms the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns
#print axioms the_same_true_scaled_event_metric_and_its_exact_small_time_leg_pay_the_uniform_ADM_stationary_square_to_the_actual_angular_model

end
end EMClassification.Tod3.C30RSeatFlux
