import TOD2_NORM_WEIGHTED_FINITE_AFFINE_JETS_R2
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2
import TOD2_NORM_ACTUAL_NULL_LAPSE_ALIGNED_O2_R4
import TOD2_NORM_ORIGINAL_FAR_CHART_GERM

/-! The actual spatial h in the single rotated end chart.
The same original zeroth Euclidean part is removed after the
real congruence; no point-dependent orthogonal axes are used. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2700000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normActualNormalizedSpatialMetric
    (H : ClassificationInput (M:=M) (S:=S)) (Q : E→L[ℝ]E)
    (x : E) (i j : Ix3) : ℝ :=
  ∑a:Ix3,∑b:Ix3,(Q (endUnitAxis i) a*Q (endUnitAxis j) b)*H.endMetric (Q x) a b

theorem norm_actual_cartesian_axes_inner (i j : Ix3) :
    inner ℝ (endUnitAxis i) (endUnitAxis j)=(if i=j then 1 else 0) := by
  rw [PiLp.inner_apply]
  have uh (a b : Ix3) : endUnitAxis a b=(if a=b then 1 else (0:ℝ)) := rfl
  simp [uh,mul_ite,eq_comm]

theorem ClassificationInput.norm_actual_normalized_spatial_O2
    (H : ClassificationInput (M:=M) (S:=S)) (δ : ℝ) (hr : δ≤H.selectedEnd.exponent)
    (Q : E→L[ℝ]E) (HQ : ∀u v:E,inner ℝ (Q u) (Q v)=inner ℝ u v) :
    ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→∀i j:Ix3,
      NormWeightedCartesianJet (fun y=>H.normActualNormalizedSpatialMetric Q y i j)
        (if i=j then 1 else 0) x
        (C*‖x‖^(-δ:ℝ)) (C*‖x‖^(-1-δ:ℝ)) (C*‖x‖^(-2-δ:ℝ)) := by
  obtain ⟨R,r,charts⟩ := H.norm_original_far_selected_chart_supply
  obtain ⟨A,a0,F⟩ := original_AFFalloff_one_coefficient H.selectedEnd.af
  obtain ⟨B,b0,G⟩ := norm_original_AF_actual_ordinary_words H.selectedEnd.af
  let T := A+B+1
  have T0 : 0<T := by positivity
  let C := 81*T
  let q := norm_original_general_null_rotation_preserves_norm Q HQ
  refine ⟨R,r,C,by positivity,fun x hx i j=>?_⟩
  let y := Q x
  have hy : R<‖y‖ := by rw [q];exact hx
  let p := H.selectedEnd.ι y
  obtain ⟨_,yO,tail,dom,_,_⟩ := charts y hy
  have far := tail y yO
  have af := H.beyond_original_radius.trans far
  have one : 1≤‖x‖ := ((le_max_right H.R 1).trans r).trans hx.le
  have oneY : 1≤‖y‖ := by rw [q];exact one
  have positive : 0<‖y‖ := zero_lt_one.trans_le oneY
  have near (a b : Ix3) : ContDiffAt ℝ 2 (fun z=>H.endMetric z a b) y :=
    (H.norm_actual_original_endMetric_contDiffAt_top p far (dom y yO) a b).of_le (by simp)
  have jets := G y af positive near
  have value := (F y af positive).1
  let f := fun a b:Ix3=>fun z:E=>H.endMetric z a b
  let w := fun n:ℝ=>‖x‖^(-n-H.selectedEnd.exponent:ℝ)
  have wpos (n : ℝ) : 0≤w n := Real.rpow_nonneg (norm_nonneg _) _
  have asym (n : ℝ) : w n≤‖x‖^(-n-δ:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one (by linarith only [hr])
  have priceA : A≤T := by dsimp [T];linarith only [b0]
  have priceB : B≤T := by dsimp [T];linarith only [a0]
  have Hjet (a b : Ix3) : NormWeightedCartesianJet (f a b) (if a=b then 1 else 0) y
      (T*w 0) (T*w 1) (T*w 2) := by
    refine ⟨near a b,?_,?_,?_⟩
    · have V := value a b 0 (by decide)
      rw [show ‖y‖=‖x‖ from q x] at V
      have V' : |f a b y-(if a=b then 1 else 0)|≤A*w 0 := by
        simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,neg_zero,sub_zero,
          zero_sub,w] using V
      exact V'.trans (mul_le_mul_of_nonneg_right priceA (wpos 0))
    · intro l
      have J := jets.1 a b l
      rw [show ‖y‖=‖x‖ from q x] at J
      exact J.trans (mul_le_mul_of_nonneg_right priceB (wpos 1))
    · intro l m
      have J := jets.2.1 a b l m
      rw [show ‖y‖=‖x‖ from q x] at J
      exact J.trans (mul_le_mul_of_nonneg_right priceB (wpos 2))
  let u := Q (endUnitAxis i)
  let v := Q (endUnitAxis j)
  have comp_i (a : Ix3) : |u a|≤1 :=
    (norm_actual_spatial_coordinate_abs_le u a).trans_eq ((q _).trans (norm_original_end_axis_unit i))
  have comp_j (b : Ix3) : |v b|≤1 :=
    (norm_actual_spatial_coordinate_abs_le v b).trans_eq ((q _).trans (norm_original_end_axis_unit j))
  have extra (a b : Ix3) : |u a*v b|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul (comp_i a) (comp_j b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have main (a b : Ix3) : NormWeightedCartesianJet (fun x=>u a*v b*f a b (Q x))
      ((u a*v b)*(if a=b then 1 else 0)) x (T*w 0) (3*(T*w 1)) (9*(T*w 2)) := by
    have Hrot := norm_weighted_cartesianJet_fixed_rotate Q q (f a b) (if a=b then 1 else 0) x
      (T*w 0) (T*w 1) (T*w 2) (Hjet a b)
    have J := norm_weighted_cartesianJet_scale (u a*v b) _ _ x _ _ _ Hrot
    have e₀ : 0≤T*w 0 := mul_nonneg T0.le (wpos 0)
    have e₁ : 0≤3*(T*w 1) := mul_nonneg (by norm_num) (mul_nonneg T0.le (wpos 1))
    have e₂ : 0≤9*(T*w 2) := mul_nonneg (by norm_num) (mul_nonneg T0.le (wpos 2))
    exact norm_weighted_cartesianJet_mono _ _ _ _ _ _ _ _ _ J
      ((mul_le_mul_of_nonneg_right (extra a b) e₀).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right (extra a b) e₁).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right (extra a b) e₂).trans_eq (one_mul _))
  let k₀ := fun n:ℝ=>T*w n
  have inn (a : Ix3) := norm_weighted_cartesianJet_sum Finset.univ
    (fun b x=>u a*v b*f a b (Q x)) (fun b=>(u a*v b)*(if a=b then 1 else 0)) x
    (fun _=>k₀ 0) (fun _=>3*k₀ 1) (fun _=>9*k₀ 2) (fun b _=>main a b)
  have out := norm_weighted_cartesianJet_sum Finset.univ
    (fun a x=>∑b:Ix3,u a*v b*f a b (Q x))
    (fun a=>∑b:Ix3,(u a*v b)*(if a=b then 1 else 0)) x
    (fun _=>∑_b:Ix3,k₀ 0) (fun _=>∑_b:Ix3,3*k₀ 1) (fun _=>∑_b:Ix3,9*k₀ 2) (fun a _=>inn a)
  have FLAT : (∑a:Ix3,∑b:Ix3,(u a*v b)*(if a=b then 1 else 0))=(if i=j then 1 else 0) := by
    have J : ∑a:Ix3,∑b:Ix3,(u a*v b)*(if a=b then 1 else 0)=inner ℝ u v := by
      rw [PiLp.inner_apply]
      simp [mul_ite]
      exact Finset.sum_congr rfl (fun a _=>mul_comm (u a) (v a))
    rw [J,HQ,norm_actual_cartesian_axes_inner]
  rw [FLAT] at out
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at out
  have price (n m : ℝ) (hm : 0≤m) (leM : m≤81) : m*(T*w n)≤C*‖x‖^(-n-δ:ℝ) := by
    have Q := mul_le_mul leM (asym n) (wpos n) (by norm_num : (0:ℝ)≤81)
    have EE := mul_le_mul_of_nonneg_left Q T0.le
    unfold C
    calc
      _= T*(m*w n) := by ring
      _≤T*(81*‖x‖^(-n-δ:ℝ)) := EE
      _=_ := by ring
  refine norm_weighted_cartesianJet_mono _ _ _ _ _ _ _ _ _ out ?_ ?_ ?_
  · convert price 0 9 (by norm_num) (by norm_num) using 1 <;> ring
  · convert price 1 27 (by norm_num) (by norm_num) using 1; ring
  · convert price 2 81 (by norm_num) le_rfl using 1; ring

end
end EMClassification
#print axioms EMClassification.norm_actual_cartesian_axes_inner
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_spatial_O2

