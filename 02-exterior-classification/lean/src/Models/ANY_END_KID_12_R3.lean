import TOD2_NORM_ORIGINAL_FAR_SPACETIME_SPATIAL_RATE_R7
import TOD2_ANY_END_KID_11_R2

import TOD2_NORM_ORIGINAL_CHRISTOFFEL_FIXED_WEIGHTS_R4
import TOD2_NORM_SAME_CUT_PHYSICAL_CURVATURE_PRICE_R7
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

/-! C30R L347–351: the actual tangential and single-normal
spacetime curvature on the original end is O(r^(-2-α)),
with one constant and one radius before choosing any direction. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 1700000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_far_spacetime_spatial_Maxwell_input
    (H : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃R≥max H.R 1,∃C₁>0,∃C₂>0,∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let j := H.endMap p
      let z := j x
      let n := H.normOriginalEndNormalWritten p x
      let e := fun i : Ix3=>fderiv ℝ j x (endUnitAxis i)
      let G := coordTensor H.raw.g p
      let w := ‖x‖^(-2-H.selectedEnd.exponent:ℝ)
      (∀a b c d,|normLowerCurvature G z (e a) (e b) (e c) (e d)|≤C₁*w) ∧
      (∀a b c,|normLowerCurvature G z (e a) (e b) (e c) n|≤C₂*w) := by
  let h := H.endMetric
  let K := H.endSecond
  let α := H.selectedEnd.exponent
  have AF : AFFalloff H.selectedEnd.R₀ α h K := H.selectedEnd.af
  obtain ⟨budget,budgetPos,words⟩ := norm_original_AF_actual_ordinary_words AF
  obtain ⟨R,hR,domPack⟩ := H.norm_original_far_selected_chart_supply
  let C₁ := 4862*budget^2+108*budget
  let C₂ := 54*budget^2+2*budget
  refine ⟨R,hR,C₁,by positivity,C₂,by positivity,?_⟩
  intro x hx
  let p := H.selectedEnd.ι x
  let O := anyEnd_normEndTailGerm H p R
  let z := H.endMap p x
  let r := ‖x‖
  let w := r^(-1-α:ℝ)
  let v := r^(-2-α:ℝ)
  obtain ⟨ho,xO,out,dom,inv,close⟩ := domPack x hx
  have hR₁ : 1≤r:=((le_max_right H.R 1).trans hR).trans hx.le
  have Hreg (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) O :=
    fun y hy=>(H.norm_actual_original_endMetric_contDiffAt_top p (out y hy) (dom y hy) i j).contDiffWithinAt
  have Jreg (i j : Ix3) : ContDiffAt ℝ (1+1) (fun y=>h y i j) x :=
    ((Hreg i j).contDiffAt (ho.mem_nhds xO)).of_le (by simp)
  obtain ⟨u0,u1,k0,k1⟩ := words x (H.beyond_original_radius.trans (out x xO))
    (zero_lt_one.trans_le hR₁) Jreg
  have hinv := norm_original_cut_metric_inverse_uniform (h x) close
  have qH (i j : Ix3) : |h x i j|≤2 := by
    let z : ℝ := if i=j then 1 else 0
    have Z : |z|≤1 := by unfold z; split <;> norm_num
    calc
      _ = |(h x i j-z)+z| := by rw [sub_add_cancel]
      _ ≤ |h x i j-z|+|z| := abs_add_le _ _
      _ ≤ _ := by linarith only [Z,close i j]
  obtain ⟨A₀,A₁⟩ := norm_original_near_far_intrinsic_connection_powers h O ho Hreg inv x xO
    r α budget hR₁ AF.1 budgetPos.le hinv u0 u1
  have ht : z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source (dom x xO)
  let M₀ := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p z ht
  have geom : OriginalCutGeomGerm (coordTensor H.raw.g p) (H.endMap p)
      (H.normOriginalEndNormalWritten p) h K x := by
    rcases H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO with
      ⟨J,N,L,T,S,U,V,W⟩
    exact ⟨J,N,L,T,S,U,V,W⟩
  obtain ⟨w0,v0,wv⟩ := norm_original_AF_power_products r α hR₁ AF.1
  have price := norm_original_same_cut_Gauss_Codazzi_coord_price _ _ _ h K x M₀ geom 2
    (9*budget*w) ((162*budget^2+9*budget)*v) (budget*w) (budget*v)
    (by norm_num) (by positivity) (by positivity) qH A₀ A₁ k0 k1
  have V : 0≤budget^2*(v-w^2) := mul_nonneg (sq_nonneg budget) (sub_nonneg.mpr wv)
  refine ⟨fun a b c d=>(price.1 a b c d).trans ?_,fun a b c=>(price.2 a b c).trans ?_⟩
  · change 3*2*(2*((162*budget^2+9*budget)*v)+6*(9*budget*w)^2)+2*(budget*w)^2≤C₁*v
    dsimp only [C₁]
    nlinarith only [V]
  · change 2*(budget*v)+6*(budget*w)*(9*budget*w)≤C₂*v
    dsimp only [C₂]
    nlinarith only [V]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_far_spacetime_spatial_Maxwell_input

