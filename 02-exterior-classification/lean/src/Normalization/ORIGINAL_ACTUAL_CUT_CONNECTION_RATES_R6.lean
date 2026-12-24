import TOD2_NORM_ACTUAL_CUT_CONNECTION_DERIVATIVE_PRICE_R7
import TOD2_NORM_ORIGINAL_CHRISTOFFEL_FIXED_WEIGHTS_R4
import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM

/-! The original h,K falloff supplies actual n+J e frame
coefficient and derivative rates for the second T estimate. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators Matrix ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4250
set_option maxHeartbeats 2400000
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_full_cut_conn_rates
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃A>0,∃B>0,∀x:E,R<‖x‖→∀i j:Ix3,∀a b:Ix4,
      let C := fun y=>normOriginalCutConnCoeff H.endMetric H.endSecond y i a b
      DifferentiableAt ℝ C x ∧ |C x|≤A*‖x‖^(-1-H.selectedEnd.exponent:ℝ) ∧
        |fderiv ℝ C x (endUnitAxis j)|≤B*‖x‖^(-2-H.selectedEnd.exponent:ℝ) := by
  let h := H.endMetric
  let K := H.endSecond
  let α := H.selectedEnd.exponent
  have AF : AFFalloff H.selectedEnd.R₀ α h K := H.selectedEnd.af
  obtain ⟨d,dp,Word⟩ := norm_original_AF_actual_ordinary_words AF
  obtain ⟨R,hR,Pack⟩ := H.norm_original_far_selected_chart_supply
  refine ⟨R,hR,16*d,by positivity,270*d^2+16*d,by positivity,?_⟩
  intro x hx i j a b
  let p := H.selectedEnd.ι x
  let O := normEndTailGerm H p R
  let r := ‖x‖
  let w := r^(-1-α:ℝ)
  let v := r^(-2-α:ℝ)
  obtain ⟨ho,xO,out,dom,inv,close⟩ := Pack x hx
  let geom := H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO
  have s1 : 1≤r := ((le_max_right H.R 1).trans hR).trans hx.le
  have rp : 0<r := zero_lt_one.trans_le s1
  have Hreg (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) O :=
    fun y hy=>(H.norm_actual_original_endMetric_contDiffAt_top p (out y hy) (dom y hy) i j).contDiffWithinAt
  have Jreg (i j : Ix3) : ContDiffAt ℝ (1+1) (fun y=>h y i j) x :=
    ((Hreg i j).contDiffAt (ho.mem_nhds xO)).of_le (by simp)
  have regK (i j : Ix3) : DifferentiableAt ℝ (fun y=>K y i j) x :=
    H.norm_original_end_actual_K_coeff_differentiable p O ho out dom inv x xO i j
  have regI (i j : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) i j) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn O h Hreg (fun y hy=>(inv y hy).ne_zero)
      i j).contDiffAt (ho.mem_nhds xO)).differentiableAt (by simp)
  have regΓ (a b : Ix3) : DifferentiableAt ℝ (fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis a) b) x :=
    by
      let v : E→E := fun y=>normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis a)
      have P : DifferentiableAt ℝ (fun w:E=>w b) (v x) :=
        (PiLp.proj 2 (fun _:Ix3=>ℝ) b).differentiableAt
      have V : DifferentiableAt ℝ v x := geom.regL (endUnitAxis i) (endUnitAxis a)
      exact P.comp x V
  obtain ⟨h1,h2,k0,k1⟩ := Word x (H.beyond_original_radius.trans (out x xO)) rp Jreg
  have I := norm_original_cut_metric_inverse_uniform (h x) close
  obtain ⟨g0,g1⟩ := norm_original_near_far_intrinsic_connection_powers h O ho Hreg inv x xO
    r α d s1 AF.1 dp.le I h1 h2
  obtain ⟨w0,v0,wv⟩ := norm_original_AF_power_products r α s1 AF.1
  have cinv (a b : Ix3) : |fderiv ℝ (fun y=>((h y)⁻¹) a b) x (endUnitAxis j)|≤36*(d*w) :=
    norm_original_far_derivative_inverse_price h O ho Hreg inv x (endUnitAxis j) xO a b (d*w)
      I (fun a b=>h1 a b j)
  have G := norm_cut_adapted_actual_conn_slot_price h K x i 2 (d*w) (9*d*w)
    (by norm_num) (by positivity) (by positivity) I k0 g0 a b
  have Step := norm_original_CutConnection_ordinary_derivative_price h K x i j regK regI regΓ
    (d*w) (d*v) 2 (36*(d*w)) ((162*d^2+9*d)*v)
    (by positivity) (by positivity) (by norm_num) (by positivity) (by positivity)
    k0 (fun a b=>k1 a b j) I cinv (fun a b=>g1 j i a b) a b
  refine ⟨Step.1,G.trans_eq (by ring),Step.2.trans ?_⟩
  change 3*(36*(d*w)*(d*w)+2*(d*v))+d*v+(162*d^2+9*d)*v≤(270*d^2+16*d)*v
  have Z : 0≤d^2*(v-w^2) := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr wv)
  nlinarith only [Z]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_full_cut_conn_rates

