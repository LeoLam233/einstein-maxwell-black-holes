import TOD2_NORM_ORIGINAL_TAIL_FARADAY_RATE_R7
import TOD2_ANY_END_KID_15_R3

import TOD2_NORM_ORIGINAL_FAR_SPACETIME_SPATIAL_RATE_R7
import TOD2_NORM_ORIGINAL_TAIL_HAMILTONIAN
import TOD2_NORM_ORIGINAL_FRAME_FARADAY_PRICE_R6

/-! The original AF initial end now supplies actual decay of
its own Maxwell field and Ricci curvature, before any timelike
rest-frame normalization of the stationary generator. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 2600000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.norm_original_tail_physical_Faraday_Ricci_decay
    (H : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃R≥max H.R 1, ∃MF>0, ∃MR>0, ∀x:E,R<‖x‖→
      let p := H.selectedEnd.ι x
      let G := coordTensor H.raw.g p
      let FF := coordTensor H.raw.F p
      let j := H.endMap p
      let n := H.normOriginalEndNormalWritten p
      ∃u:Ix3→E,let e : Ix4→F := Fin.cases (n x) (fun i=>(fderiv ℝ j x) (u i))
        (∀i,‖u i‖≤2) ∧
        (∀a b,chartB G (j x) (e a) (e b)=normDFrame a b) ∧
        (∀a b,|normFramePullMat (normFrameRows e) (FF (j x)) a b|≤
          MF*‖x‖^(-1-H.selectedEnd.exponent/2:ℝ)) ∧
        (∀a b,|normActualHamiltonianRicci G (j x) e a b|≤MR*‖x‖^(-2-H.selectedEnd.exponent:ℝ)) := by
  let α := H.selectedEnd.exponent
  let h := H.endMetric
  let K := H.endSecond
  have AF : AFFalloff H.selectedEnd.R₀ α h K := H.selectedEnd.af
  obtain ⟨A,Ap,af⟩ := original_AFFalloff_one_coefficient AF
  obtain ⟨R₁,r₁,B₁,b₁,_,_,C⟩ := H.norm_original_far_spacetime_spatial_Maxwell_input
  obtain ⟨R₂,r₂,Ham⟩ := H.norm_original_far_same_cut_Hamiltonian
  obtain ⟨R₃,r₃,Pack⟩ := H.norm_original_far_selected_chart_supply
  let R := max R₁ (max R₂ R₃)
  let Ctot := 1296*B₁+3888*A^2
  have cp : 0<Ctot := by dsimp [Ctot];positivity
  refine ⟨R,r₁.trans (le_max_left _ _),Real.sqrt (9*Ctot),Real.sqrt_pos.mpr (by positivity),
    144*Ctot,by positivity,?_⟩
  intro x hx
  let p := H.selectedEnd.ι x
  let j := H.endMap p
  let n := H.normOriginalEndNormalWritten p
  let G := coordTensor H.raw.g p
  let FF := coordTensor H.raw.F p
  let z := j x
  let O := anyEnd_normEndTailGerm H p R₃
  let r := ‖x‖
  let w := r^(-1-α:ℝ)
  let v := r^(-2-α:ℝ)
  let y := r^(-1-α/2:ℝ)
  have x₁ : R₁<r := (le_max_left _ _).trans_lt hx
  have x₂ : R₂<r := ((le_max_left R₂ R₃).trans (le_max_right _ _)).trans_lt hx
  have x₃ : R₃<r := ((le_max_right R₂ R₃).trans (le_max_right _ _)).trans_lt hx
  have r1 : 1≤r := ((le_max_right H.R 1).trans r₁).trans x₁.le
  have rp : 0<r := zero_lt_one.trans_le r1
  have q := Pack x x₃
  change IsOpen O ∧ x∈O ∧ (∀y∈O,H.R<‖y‖) ∧
      (∀y∈O,H.selectedEnd.ι y∈(extChartAt STModel p).source) ∧
      (∀y∈O,IsUnit (h y).det) ∧
      (∀i j,|h x i j-(if i=j then 1 else 0)|≤1/6) at q
  obtain ⟨ho,xO,out,dom,inv,_⟩ := q
  have ht : z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source (dom x xO)
  let M₀ := actualMetricConnectionAt H.raw.g H.raw.g_smooth H.raw.lorentz p z ht
  have D : OriginalCutGeomGerm G j n h K x := by
    rcases H.norm_original_cut_geometry_actual_germ p O ho out dom inv x xO with
      ⟨J,N,L,T,S,U,V,W⟩
    exact ⟨J,N,L,T,S,U,V,W⟩
  obtain ⟨em,_⟩ := H.norm_actual_cut_ambient_EM_same_tensor p x (dom x xO)
  obtain ⟨u,ub,uo,Hf⟩ := Ham x x₂
  have kprice (i j : Ix3) : |K x i j|≤A*w := by
    have z0 := (af x (H.beyond_original_radius.trans (out x xO)) rp).2 i j 0 (by decide)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero] at z0
    simpa only [w,r,show -(1+α)= -1-α by ring] using z0
  obtain ⟨w0,_,wv⟩ := norm_original_AF_power_products r α r1 AF.1
  have price := norm_original_cut_physical_Faraday_from_tangent_coordinate_curvature G FF j n h K x M₀ D
    em u ub uo (B₁*v) (A*w) (mul_nonneg Ap.le w0) kprice (C x x₁).1 Hf
  have V : 1296*(B₁*v)+3*(36*(A*w))^2≤Ctot*v := by
    dsimp only [Ctot]
    exact (by nlinarith only [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr wv)])
  have y0 : 0≤y := Real.rpow_nonneg rp.le _
  have ys : y^2=v := by
    dsimp only [y,v]
    rw [pow_two,←Real.rpow_add rp]
    congr 1
    ring
  have sqrtV : Real.sqrt v=y := by rw [←ys,Real.sqrt_sq y0]
  refine ⟨u,ub,uo,?_,?_⟩
  · intro a b
    refine (price.1 a b).trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left V (by norm_num))).trans_eq ?_)
    rw [←mul_assoc,Real.sqrt_mul (by positivity : 0≤9*Ctot),sqrtV]
  · intro a b
    exact (price.2 a b).trans ((mul_le_mul_of_nonneg_left V (by norm_num)).trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.norm_original_tail_physical_Faraday_Ricci_decay

