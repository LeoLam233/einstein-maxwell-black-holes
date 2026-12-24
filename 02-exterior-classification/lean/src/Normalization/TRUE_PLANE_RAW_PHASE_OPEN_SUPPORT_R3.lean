import TOD2_NORM_ACTUAL_NULL_ONE_FIXED_FRAME_ALL_TRUE_PLANES_R3
import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2
import TOD2_NORM_ACTUAL_TRANSVERSE_SHIFT_TRAJECTORY_WORDS_R3
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Open physical phase support for the actual null planes.
The radius cutoffs fixed in the original end hold on a real
neighborhood of each same-plane point, not just the plane.
This allows taking the vertical derivative in the mixed
Maxwell calculation without introducing an auxiliary solution. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP
open scoped Topology ContDiff Matrix
noncomputable section
set_option maxRecDepth 4610
set_option maxHeartbeats 3900000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder

theorem norm_actual_far_graph_point_and_nearby_are_in_original_open_tail
    (R Z δ:ℝ) (z0:0<Z) (d0:0<δ) (zr:R<Z/2)
    (v:X→ℝ) (vreg:ContDiff ℝ 2 v) (amp:∀x,|v x|≤normTransverseRadius Z x/4) (x:X) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    R<‖P (0,x)‖ ∧ (∀ᶠ y in 𝓝 ((0,x):U), R<‖P y‖) := by
  intro P
  obtain ⟨_,hZ,hR,_,_⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v amp x
  have pt : R<‖P (0,x)‖ := zr.trans_le ((div_le_div_of_nonneg_right hZ (by norm_num : (0:ℝ)≤2)).trans hR)
  have c : ContinuousAt (fun y:U=>‖P y‖) (0,x) :=
    ((norm_actual_physical_collar_map_is_C2 Z v (0,x) vreg.contDiffAt).continuousAt).norm
  exact ⟨pt,c.preimage_mem_nhds (Ioi_mem_nhds pt)⟩

theorem norm_actual_far_graph_raw_phase_at_each_nearby_point
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (Z δ K τ R:ℝ)
    (z0:0<Z) (d0:0<δ) (k0:0≤K)
    (v:X→ℝ) (vreg:ContDiff ℝ 2 v) (amp:∀x,|v x|≤normTransverseRadius Z x/4)
    (x:X)
    (physical:∀x:E,R<‖x‖→
      let W := fun n:ℝ=>K*‖x‖^(-n-δ:ℝ)
      0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
      (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
      (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) ∧
      1/2≤b x 2 ∧
      (∀i:Fin 2,NormWeightedCartesianJet (fun y=>normActualTransverseShiftRatio b y i) 0 x (W 0) (W 1) (W 2)) ∧
      (h x)ᵀ=h x)
    (plateau:∃ρ:ℝ, R<ρ ∧ 0<ρ ∧ ρ<Z/2 ∧ K*ρ^(-δ:ℝ)≤τ) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    ∀ᶠ a in 𝓝 ((0,x):U),let y := P a
      DifferentiableAt ℝ f y ∧ (∀i,DifferentiableAt ℝ (fun z=>b z i) y) ∧
      0<f y ∧ (∀i j,h y i j=h y j i) ∧ 1/2≤b y 2 ∧
      (∀i j:Ix3,|h y i j-(if i=j then 1 else 0)|≤τ) ∧
      ∀i:Fin 2,|normActualTransverseShiftRatio b y i|≤τ := by
  intro P
  obtain ⟨ρ,hρ,ρ0,ρz,price⟩ := plateau
  filter_upwards [(norm_actual_far_graph_point_and_nearby_are_in_original_open_tail ρ Z δ z0 d0 ρz v vreg amp x).2]
    with a ha
  let y := P a
  have near : ρ<‖y‖ := ha
  obtain ⟨f0,fr,br,hr,B,qr,hS⟩ := physical y (hρ.trans near)
  have s : K*‖y‖^(-δ:ℝ)≤τ := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ρ0 near.le (neg_nonpos.mpr d0.le)) k0).trans price
  have hτ : (fun n:ℝ=>K*‖y‖^(-n-δ:ℝ)) 0≤τ := by simpa only [neg_zero,zero_sub] using s
  refine ⟨fr.reg.differentiableAt (by decide),fun i=>(br i).reg.differentiableAt (by decide),
    f0,fun i j=>?_,B,fun i j=>?_,fun i=>?_⟩
  · exact (congrFun (congrFun hS i) j).symm
  · simpa only [neg_zero,zero_sub] using (hr i j).value.trans hτ
  · simpa only [sub_zero,neg_zero,zero_sub] using (qr i).value.trans hτ

theorem norm_actual_true_buffer_for_the_same_open_phase
    (R K δ τ:ℝ) (k0:0≤K) (d0:0<δ) (t0:0<τ) :
    ∃Z₀≥1,∀Z≥Z₀,∃ρ:ℝ,R<ρ ∧ 0<ρ ∧ ρ<Z/2 ∧ K*ρ^(-δ:ℝ)≤τ := by
  have lim := _root_.tendsto_rpow_neg_atTop d0
  have ep : 0<τ/(K+1) := div_pos t0 (by linarith only [k0])
  obtain ⟨P,price⟩ := eventually_atTop.mp (lim.eventually (Iio_mem_nhds ep))
  let Z₀ := max 1 (4*(max R (max P 1)+1))
  refine ⟨Z₀,le_max_left _ _,fun Z hZ=>?_⟩
  have ge : 4*(max R (max P 1)+1)≤Z := (le_max_right _ _).trans hZ
  have z0 : 0<Z := zero_lt_one.trans_le ((le_max_left _ _).trans hZ)
  have le₀ : R≤max R (max P 1) := le_max_left _ _
  have le₁ : P≤max R (max P 1) := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨Z/4,by linarith only [ge,le₀],by positivity,by linarith only [z0],?_⟩
  have p := (price (Z/4) (by linarith only [ge,le₁])).le
  have h := mul_le_mul_of_nonneg_left p (show 0≤K+1 by linarith only [k0])
  have hh : (K+1)*(τ/(K+1))=τ := by field_simp [show K+1≠0 by linarith only [k0]]
  rw [hh] at h
  exact (mul_le_mul_of_nonneg_right (show K≤K+1 by linarith) (Real.rpow_nonneg (by positivity) _)).trans h

theorem norm_true_plane_same_tilt_uniform_decay
    (q:E→Fin 2→ℝ) (Z δ K L A:ℝ)
    (z0:0<Z) (za:A<Z/2) (d0:0<δ) (k0:0≤K) (l0:0≤L)
    (v:X→ℝ) (vr:ContDiff ℝ 2 v) (vamp:∀x,|v x|≤normTransverseRadius Z x/4)
    (slope:∀x i,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L*(normTransverseRadius Z x)^(-δ:ℝ))
    (B:∀y:E,A<‖y‖→∀i:Fin 2,NormWeightedCartesianJet
      (fun w=>q w i) 0 y (K*‖y‖^(-δ:ℝ)) (K*‖y‖^(-1-δ:ℝ)) (K*‖y‖^(-2-δ:ℝ))) :
    ContDiff ℝ 1 (normActualPhysicalTiltOnPlane q Z v) ∧
    ∀x,‖normActualPhysicalTiltOnPlane q Z v x‖≤(L+K*2^δ)*(normTransverseRadius Z x)^(-δ:ℝ) := by
  refine ⟨norm_actual_real_planar_tilt_C1 q Z v vr (fun x i=>?_ ),fun x=>?_⟩
  · have h := (norm_actual_far_graph_point_and_nearby_are_in_original_open_tail A Z δ z0 d0 za v vr vamp x).1
    exact ((B _ h i).reg.of_le (by decide))
  · have h := norm_actual_transverse_graph_shift_A_Aw_from_original_phase q Z v x δ K L A
      z0 za d0 k0 l0 vr vamp (slope x) B
    unfold normActualPhysicalTiltOnPlane
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (h 0).1 (h 1).1

end
end EMClassification
#print axioms EMClassification.norm_actual_far_graph_point_and_nearby_are_in_original_open_tail
#print axioms EMClassification.norm_actual_far_graph_raw_phase_at_each_nearby_point
#print axioms EMClassification.norm_actual_true_buffer_for_the_same_open_phase
#print axioms EMClassification.norm_true_plane_same_tilt_uniform_decay
