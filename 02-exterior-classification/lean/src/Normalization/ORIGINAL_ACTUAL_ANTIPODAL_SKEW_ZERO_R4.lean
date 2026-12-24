import TOD2_NORM_ORIGINAL_ACTUAL_LOWER_CONE_AT_END_R2
import TOD2_NORM_KID_ACTUAL_AXIS_SECANT_SLOPES_R3

/-! The original selected end is timelike before normalization.
Its positive and negative secant limits both belong to the same
closed future cone, now proved from the original lower components.
This kills the whole common skew limit. -/
namespace EMClassification
open Matrix Set Filter Function Tod4
open scoped Matrix Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2200000
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_global_true_KID_skew
    (H : ClassificationInput (M:=M) (S:=S)) (x : E) (a b : Ix4) :
    H.normOriginalGlobalKillingSkew x a b+H.normOriginalGlobalKillingSkew x b a=0 := by
  unfold ClassificationInput.normOriginalGlobalKillingSkew
  rw [actualExteriorOne_eval,actualExteriorOne_eval]
  unfold exteriorOneAt
  simp only [_root_.sub_apply, ContinuousLinearMap.flip_apply]
  ring

theorem ClassificationInput.norm_original_actual_common_skew_limit_zero
    (H : ClassificationInput (M:=M) (S:=S)) (R B C : ℝ) (hR : 0<R)
    (hB : 0≤B) (hC : 0≤C)
    (J : Ix4×Ix4→ℝ)
    (limitL : ∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>fun k:Ix4×Ix4=>
      H.normOriginalGlobalKillingSkew (r • u) k.1 k.2) atTop (𝓝 J))
    (actual : ∀x:E,R≤‖x‖→
      let T := H.normOriginalGlobalKillingRows
      ContDiffAt ℝ 1 T x ∧ ‖T x‖/‖x‖≤B ∧
        ∀i:Ix3,∀a:Ix4,|fderiv ℝ T x (endUnitAxis i) a-H.normOriginalGlobalKillingSkew x i.succ a|≤
          C*‖x‖^(-1-H.selectedEnd.exponent:ℝ)*‖T x‖) :
    J=0 := by
  let T := H.normOriginalGlobalKillingRows
  let L : E→Ix4×Ix4→ℝ := fun x k=>H.normOriginalGlobalKillingSkew x k.1 k.2
  let α := H.selectedEnd.exponent
  have ha : 0<α := H.selectedEnd.af.1
  obtain ⟨r₁,_,Cau⟩ := H.norm_original_actual_covariant_Killing_cut_cone
  obtain ⟨r₂,_,A,Ap,Mat⟩ := H.norm_original_inverse_spatial_end_uniform_identity_rate
  let row := fun (i:Ix3) (a:Ix4)=>J (i.succ,a)
  have hU (i:Ix3) (s:ℝ) (hs:|s|=1) : ‖s • endUnitAxis i‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,hs,norm_original_end_axis_unit,mul_one]
  have pair (i:Ix3) (s:ℝ) (hs:|s|=1) :
      (s • row i) 0≤0 ∧ (∑j:Ix3,((s • row i) j.succ)^2)≤((s • row i) 0)^2 := by
    let u := s • endUnitAxis i
    let h := fun r:ℝ=>(H.endMetric (r • u))⁻¹
    let X := fun r:ℝ=>r⁻¹ • T (r • u)
    have Xlim : Tendsto X atTop (𝓝 (s • row i)) := norm_KID_actual_signed_axis_secant T L J
      R α B C hR ha hB hC i s hs (norm_original_end_axis_unit i) (limitL u (hU i s hs))
      (fun x hx=>⟨(actual x hx).1,(actual x hx).2.1,(actual x hx).2.2 i⟩)
    have n (r:ℝ) (hr:0<r) : ‖r • u‖=r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hU i s hs,mul_one]
    have Hlim (j k:Ix3) : Tendsto (fun r=>h r j k) atTop (𝓝 (if j=k then 1 else 0)) := by
      let z : ℝ := if j=k then 1 else 0
      have zero : Tendsto (fun r:ℝ=>A*r^(-α:ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop ha).const_mul A
      have Q : Tendsto (fun r=>h r j k-z) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ zero
        filter_upwards [eventually_gt_atTop (max r₂ 0)] with r hr
        have pos : 0<r := (le_max_right _ _).trans_lt hr
        have H := Mat (r • u) (by rw [n r pos];exact (le_max_left _ _).trans_lt hr) j k
        rw [n r pos] at H
        simpa only [Real.norm_eq_abs] using H
      simpa only [sub_add_cancel,zero_add] using Q.add (tendsto_const_nhds (x:=z))
    have cone : ∀ᶠ r in atTop,X r 0≤0 ∧ normOriginalLowerConePair (h r) (X r)≤0 := by
      filter_upwards [eventually_gt_atTop (max r₁ 0)] with r hr
      have p : 0<r := (le_max_right _ _).trans_lt hr
      have v : r₁<‖r • u‖ := by rw [n r p];exact (le_max_left _ _).trans_lt hr
      have t := Cau (r • u) v
      refine ⟨mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr p.le) t.1.le,?_⟩
      change normOriginalLowerConePair (h r) (r⁻¹ • T (r • u))≤0
      rw [norm_actual_lower_cone_scale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) t.2.le
    exact norm_actual_lower_cone_at_flat_limit h X (s • row i) Hlim Xlim cone
  have Z (i:Ix3) : row i=0 := norm_actual_opposite_lower_causal_vectors_zero (row i)
    (by simpa only [one_smul] using pair i 1 (by norm_num))
    (by simpa only [neg_one_smul] using pair i (-1) (by norm_num))
  have sk (a b : Ix4) : J (a,b)+J (b,a)=0 := by
    have w : Tendsto (fun r:ℝ=>L (r • endUnitAxis 0)) atTop (𝓝 J) :=
      limitL (endUnitAxis 0) (norm_original_end_axis_unit 0)
    have u (k : Ix4×Ix4) : Tendsto (fun r=>L (r • endUnitAxis 0) k) atTop (𝓝 (J k)) :=
      (continuous_apply k).continuousAt.tendsto.comp w
    have q : (fun r:ℝ=>L (r • endUnitAxis 0) (a,b)+L (r • endUnitAxis 0) (b,a))=(fun _=> (0:ℝ)) :=
      funext (fun r=>H.norm_original_global_true_KID_skew (r • endUnitAxis 0) a b)
    have out := (u (a,b)).add (u (b,a))
    rw [q] at out
    exact tendsto_nhds_unique out tendsto_const_nhds
  funext k
  obtain ⟨a,b⟩ := k
  change J (a,b)=0
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => linarith only [sk 0 0]
    | succ b =>
      have z : J (b.succ,0)=0 := congrFun (Z b) 0
      linarith only [sk 0 b.succ,z]
  | succ a => exact congrFun (Z a) b

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_global_true_KID_skew
#print axioms EMClassification.ClassificationInput.norm_original_actual_common_skew_limit_zero

