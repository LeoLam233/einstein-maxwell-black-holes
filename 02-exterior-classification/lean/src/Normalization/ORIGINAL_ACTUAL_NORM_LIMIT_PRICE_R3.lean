import TOD2_NORM_ORIGINAL_LORENTZ_PAIR_LIMIT_PRICE_R2
import TOD2_NORM_ORIGINAL_ACTUAL_LAPSE_SHIFT_READ_R4
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! From the original physical coordinate limits to the real
norm margin used by section 3, once strict timelikeness of the
limit is proved. The quantitative zeroth-order read is also
the genuine null-branch f=O(r^-α) input. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped BigOperators Topology ContDiff Manifold
noncomputable section
set_option maxRecDepth 4250
set_option maxHeartbeats 2200000
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normOriginalActualStationarySquare
    (H : ClassificationInput (M:=M) (S:=S)) (x : E) : ℝ :=
  let p := H.selectedEnd.ι x
  H.g p (H.T p) (H.T p)

theorem ClassificationInput.norm_original_actual_stationary_square_rate
    (H : ClassificationInput (M:=M) (S:=S)) (p : Ix4→ℝ) (R C : ℝ) (hC : 0<C)
    (ray : ∀x:E,R≤‖x‖→‖H.normOriginalGlobalKillingRows x‖≤C ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤C*‖x‖^(-H.selectedEnd.exponent:ℝ)) :
    ∃R'≥max H.R R,∃D>0,∀x:E,R'<‖x‖→
      |H.normOriginalActualStationarySquare x-
        (-(p 0)^2+∑i:Ix3,(p i.succ)^2)|≤D*‖x‖^(-H.selectedEnd.exponent:ℝ) := by
  obtain ⟨A,hA,B,hB,K⟩ := H.norm_original_inverse_spatial_end_uniform_identity_rate
  obtain ⟨R₀,hR₀,S⟩ := H.norm_original_actual_KID_lapse_shift_relation
  let L := ‖p‖+C+1
  have cL : 0<L := by positivity
  let D := 9*B*L^2+8*L*C
  have cD : 0<D := by unfold D;positivity
  let r := max (max A R₀) (max H.R R)
  refine ⟨r,le_max_right _ _,D,cD,fun x hx=>?_⟩
  let z := H.normOriginalGlobalKillingRows x
  let w := ‖x‖^(-H.selectedEnd.exponent:ℝ)
  have nearA : A<‖x‖ := (le_max_left A R₀).trans_lt ((le_max_left (max A R₀) (max H.R R)).trans_lt hx)
  have near0 : R₀<‖x‖ := (le_max_right A R₀).trans_lt ((le_max_left (max A R₀) (max H.R R)).trans_lt hx)
  have nearR : R≤‖x‖ := ((le_max_right H.R R).trans (le_max_right (max A R₀) (max H.R R))).trans hx.le
  have zw (i : Ix4) : |z i|≤L := by
    have Q := (pi_norm_le_iff_of_nonneg hC.le).mp (ray x nearR).1 i
    have Flo : C≤L := by dsimp [L];linarith only [norm_nonneg p]
    exact (by simpa only [z,Real.norm_eq_abs] using Q : |z i|≤C).trans Flo
  have pw (i : Ix4) : |p i|≤L := by
    have P := (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mp (le_rfl : ‖p‖≤‖p‖) i
    exact (by simpa only [Real.norm_eq_abs] using P : |p i|≤‖p‖).trans
      (by dsimp [L];linarith only [hC])
  have close (i : Ix4) : |z i-p i|≤C*w := by
    have F : 0≤C*w := mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)
    have comp := (pi_norm_le_iff_of_nonneg F).mp (ray x nearR).2 i
    simpa only [Pi.sub_apply,Real.norm_eq_abs,z] using comp
  have q := norm_original_lower_pair_matrix_lipschitz (H.endMetric x)⁻¹ z p L (B*w) (C*w)
    cL.le (K x nearA) zw pw close
  have physical : H.normOriginalActualStationarySquare x=
      normOriginalLowerConePair (H.endMetric x)⁻¹ z := by
    have e := (S x near0).2.2
    change (-z 0)^2=(-H.normOriginalActualStationarySquare x)+
      ∑i:Ix3,∑j:Ix3,((H.endMetric x)⁻¹) i j*z i.succ*z j.succ at e
    unfold normOriginalLowerConePair
    nlinarith only [e]
  have flat : normOriginalLowerConePair (fun i j=>if i=j then 1 else 0) p=
      -(p 0)^2+∑i:Ix3,(p i.succ)^2 := by simp [normOriginalLowerConePair,ite_mul,pow_two]
  rw [←physical,flat] at q
  exact q.trans_eq (by unfold D w;ring)

theorem ClassificationInput.norm_actual_uniform_margin_from_timelike_limit
    (H : ClassificationInput (M:=M) (S:=S)) (p : Ix4→ℝ) (R C : ℝ) (hC : 0<C)
    (ray : ∀x:E,R≤‖x‖→‖H.normOriginalGlobalKillingRows x‖≤C ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤C*‖x‖^(-H.selectedEnd.exponent:ℝ))
    (timelike : (∑i:Ix3,(p i.succ)^2)<(p 0)^2) :
    ∃δ>0,∃R₁,∀x:E,R₁≤‖x‖→
      H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x))≤ -δ := by
  obtain ⟨A,_,D,_,Q⟩ := H.norm_original_actual_stationary_square_rate p R C hC ray
  let κ := (p 0)^2-(∑i:Ix3,(p i.succ)^2)
  have hκ : 0<κ := sub_pos.mpr timelike
  have t : Tendsto (fun r:ℝ=>D*r^(-H.selectedEnd.exponent:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop H.selectedEnd.af.1).const_mul D
  have f : ∀ᶠ r:ℝ in atTop,D*r^(-H.selectedEnd.exponent:ℝ)<κ/2 :=
    t.eventually (Iio_mem_nhds (half_pos hκ))
  obtain ⟨B,b⟩ := eventually_atTop.mp f
  refine ⟨κ/2,half_pos hκ,max (A+1) B,fun x hx=>?_⟩
  have q := Q x (by have z := (le_max_left (A+1) B).trans hx;linarith only [z])
  have h := (le_abs_self _).trans q
  have j := b ‖x‖ ((le_max_right (A+1) B).trans hx)
  change H.normOriginalActualStationarySquare x≤ -(κ/2)
  dsimp [κ] at ⊢ j
  linarith only [h,j]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_actual_stationary_square_rate
#print axioms EMClassification.ClassificationInput.norm_actual_uniform_margin_from_timelike_limit

