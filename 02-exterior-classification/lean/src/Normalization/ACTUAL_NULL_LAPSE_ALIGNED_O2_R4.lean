import TOD2_NORM_ORIGINAL_LAPSE_ACTUAL_TWO_JETS_R5
import TOD2_NORM_ACTUAL_LINEAR_ROTATION_WORDS_R4
import TOD2_NORM_NULL_LIMIT_SHIFT_EXACT
import TOD2_NORM_ORIGINAL_ACTUAL_NORM_LIMIT_PRICE_R3
import TOD2_NORM_ORIGINAL_ACTUAL_KID_LIMIT_CAUSAL_R2

/-! The exact f in the original normalized null branch.
The positive rescaling acts on the flow parameter once,
and the same fixed Euclidean rotation acts at all radii.
Its C² and all three O₂ weights follow from the original H. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4360
set_option maxHeartbeats 2800000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def ClassificationInput.normActualNormalizedNullLapse
    (H : ClassificationInput (M:=M) (S:=S)) (a : ℝ) (Q : E→L[ℝ]E) (x : E) : ℝ :=
  a⁻¹^2 * H.normOriginalActualLapseSquare (Q x)

theorem norm_original_general_null_rotation_preserves_norm
    (Q : E→L[ℝ]E) (q : ∀u v:E,inner ℝ (Q u) (Q v)=inner ℝ u v) (x : E) :
    ‖Q x‖=‖x‖ := by
  have j := q x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at j
  exact le_antisymm (le_of_sq_le_sq j.le (norm_nonneg _)) (le_of_sq_le_sq j.ge (norm_nonneg _))

theorem ClassificationInput.norm_actual_normalized_null_lapse_O2
    (H : ClassificationInput (M:=M) (S:=S)) (p : Ix4→ℝ) (r A δ : ℝ)
    (a0 : 0<A) (_d0 : 0<δ) (dh : δ≤H.selectedEnd.exponent)
    (future : p 0<0) (null : ∑i:Ix3,(p i.succ)^2=(p 0)^2)
    (rate : ∀x:E,r≤‖x‖→‖H.normOriginalGlobalKillingRows x‖≤A ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤A*‖x‖^(-H.selectedEnd.exponent:ℝ)) :
    ∃Q:E→L[ℝ]E, Function.Involutive Q ∧
      (∀u v:E,inner ℝ (Q u) (Q v)=inner ℝ u v) ∧
      (∀u,inner ℝ (WithLp.toLp 2 (fun i:Ix3=>p i.succ)) (Q u)=
        (-p 0)*inner ℝ (endUnitAxis (2:Ix3)) u) ∧
      ∃R≥max H.R 1,∃C>0,∀x:E,R<‖x‖→
        let f := H.normActualNormalizedNullLapse (-p 0) Q
        ContDiffAt ℝ 2 f x ∧ 0<f x ∧ f x≤C*‖x‖^(-δ:ℝ) ∧
        (∀i:Ix3,|D f (endUnitAxis i) x|≤C*‖x‖^(-1-δ:ℝ)) ∧
        ∀i j:Ix3,|D (D f (endUnitAxis i)) (endUnitAxis j) x|≤C*‖x‖^(-2-δ:ℝ) := by
  obtain ⟨a,Q,W,P,b⟩ := norm_original_true_null_shift_alignment p future null
  obtain ⟨R₁,r₁,C,c0,B⟩ := H.norm_original_actual_lapse_square_derivative_weights
  obtain ⟨R₂,_,K,k0,N⟩ := H.norm_original_actual_stationary_square_rate p r A a0 rate
  let c := ((-p 0)⁻¹)^2
  have cp : 0<c := sq_pos_of_ne_zero (inv_ne_zero a.ne')
  let f₀ := H.normOriginalActualLapseSquare
  refine ⟨Q,W,P,b,max R₁ R₂,r₁.trans (le_max_left _ _),c*(K+9*C),by positivity,?_⟩
  intro x hx f
  let q := Q x
  have qs : ‖q‖=‖x‖ := norm_original_general_null_rotation_preserves_norm Q P x
  have x₁ : R₁<‖q‖ := by rw [qs]; exact (le_max_left R₁ R₂).trans_lt hx
  have x₂ : R₂<‖q‖ := by rw [qs]; exact (le_max_right R₁ R₂).trans_lt hx
  have xone : 1≤‖x‖ := ((le_max_right H.R 1).trans r₁).trans ((le_max_left _ _).trans hx.le)
  have aR := B q x₁
  have same : f=(fun y=>c*f₀ (Q y)) := rfl
  have fp : 0<f x := mul_pos cp aR.2.1
  have Z : f₀ q≤K*‖x‖^(-H.selectedEnd.exponent:ℝ) := by
    have h := N q x₂
    rw [null,show -(p 0)^2+(p 0)^2=0 by ring,sub_zero,qs] at h
    have fRead : f₀ q= -(H.normOriginalActualStationarySquare q) := rfl
    rw [fRead]
    exact (neg_le_abs _).trans h
  have power (j : ℝ) : ‖x‖^(-j-H.selectedEnd.exponent:ℝ)≤‖x‖^(-j-δ:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le xone (by linarith only [dh])
  have rd : ContDiffAt ℝ 2 (fun y=>f₀ (Q y)) x :=
    ContDiffAt.comp (g:=f₀) (f:=Q) x aR.1 Q.contDiff.contDiffAt
  have D₁ (i : Ix3) : D f (endUnitAxis i) x=c*D (fun y=>f₀ (Q y)) (endUnitAxis i) x := by
    rw [same,norm_actual_ordinary_partial_mul (fun _ : E=>c) _ x _
      (differentiableAt_const c) (rd.differentiableAt (by decide))]
    simp [normActualOrdinaryPartial]
  have D₂ (i j : Ix3) : D (D f (endUnitAxis i)) (endUnitAxis j) x=
      c*D (D (fun y=>f₀ (Q y)) (endUnitAxis i)) (endUnitAxis j) x := by
    let w := fun y=>f₀ (Q y)
    have ev : D f (endUnitAxis i)=ᶠ[𝓝 x] (fun y=>c*D w (endUnitAxis i) y) := by
      filter_upwards [rd.eventually (by decide)] with y h
      rw [same,norm_actual_ordinary_partial_mul (fun _ : E=>c) w y _
        (differentiableAt_const c) (h.differentiableAt (by decide))]
      simp [normActualOrdinaryPartial]
    have step : D (D f (endUnitAxis i)) (endUnitAxis j) x=
        D (fun y=>c*D w (endUnitAxis i) y) (endUnitAxis j) x :=
      congrArg (fun L:E→L[ℝ]ℝ=>L (endUnitAxis j)) ev.fderiv_eq
    rw [step,norm_actual_ordinary_partial_mul (fun _ : E=>c) _ x _
      (differentiableAt_const c) (norm_actual_ordinary_partial_C1 w x _ rd)]
    simp [normActualOrdinaryPartial,w]
  have prices (i j : Ix3) := norm_actual_rotated_scalar_words_price f₀ Q
    (norm_original_general_null_rotation_preserves_norm Q P) x aR.1
    (C*‖q‖^(-1-H.selectedEnd.exponent:ℝ)) (C*‖q‖^(-2-H.selectedEnd.exponent:ℝ))
    i j aR.2.2.1 aR.2.2.2
  have kc : 0≤K+9*C := by positivity
  have C₀ : K≤K+9*C := by linarith only [c0]
  have C₁ : 3*C≤K+9*C := by linarith only [k0,c0]
  have C₂ : 9*C≤K+9*C := by linarith only [k0]
  refine ⟨same.symm ▸ contDiffAt_const.mul rd,fp,?_,?_,?_⟩
  · change c*f₀ q≤_
    have zz : ‖x‖^(-H.selectedEnd.exponent:ℝ)≤‖x‖^(-δ:ℝ) := by simpa only [neg_zero,zero_sub] using power 0
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Z.trans (mul_le_mul C₀ zz (Real.rpow_nonneg (norm_nonneg _) _) kc)) cp.le
  · intro i
    have h := (prices i i).1
    rw [qs] at h
    rw [D₁ i,abs_mul,abs_of_pos cp,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.trans_eq (by ring)).trans
      (mul_le_mul C₁ (power 1) (Real.rpow_nonneg (norm_nonneg _) _) kc)) cp.le
  · intro i j
    have h := (prices i j).2
    rw [qs] at h
    rw [D₂ i j,abs_mul,abs_of_pos cp,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.trans_eq (by ring)).trans
      (mul_le_mul C₂ (power 2) (Real.rpow_nonneg (norm_nonneg _) _) kc)) cp.le

end
end EMClassification
#print axioms EMClassification.norm_original_general_null_rotation_preserves_norm
#print axioms EMClassification.ClassificationInput.norm_actual_normalized_null_lapse_O2

