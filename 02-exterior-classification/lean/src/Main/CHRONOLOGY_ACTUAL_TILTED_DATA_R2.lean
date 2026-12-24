import CHRONOLOGY_ACTUAL_CENTERED_DATA_R3
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/- Original checked-digest draft block: ACTUAL_CHART_TILT_QUADRATIC -/
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the strict inward shift to the actual symmetric bilinear
matrix on the written common chart. Its zero-order coefficient change
is the only loss; no derivative of the curve's direction is used. -/
theorem chronologyWrittenTilt_timelike
    (B Bshift : E →L[ℝ] E →L[ℝ] ℝ) (w e : E) (δ M K : ℝ)
    (hδ : 0 < δ) (hK : 0 < K) (hMK : M < K)
    (hold : B w w ≤ 0) (hcoeff : Bshift w w - B w w ≤ M*δ)
    (hpair : Bshift w e ≤ -(1/2)) (he : Bshift e e ≤ 0)
    (hsym : Bshift e w = Bshift w e) :
    Bshift (w+(K*δ) • e) (w+(K*δ) • e) < 0 := by
  have hcalc : Bshift (w+(K*δ) • e) (w+(K*δ) • e) =
      Bshift w w + 2*(K*δ)*Bshift w e + (K*δ)^2*Bshift e e := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    ring
  rw [hcalc]
  have hcross := mul_le_mul_of_nonneg_left hpair
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg hK.le hδ.le))
  have hsq := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (K*δ)) he
  have hgain := mul_lt_mul_of_pos_right hMK hδ
  nlinarith only [hcross, hsq, hgain, hold, hcoeff]

end EMClassification

/- Original checked-digest draft block: ACTUAL_SHIFTED_FRAME_PRICE -/
open scoped NNReal

namespace EMClassification

/-- Pay the point-shift loss from the uniform Lipschitz constants of the
same 16 actual metric components and the already normalized velocity
bound. No control of the curve's second derivative is involved. -/
theorem chronologyWritten_shiftLipschitzLoss
    (B : SpaceTimeModel → SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ)
    (K : Set SpaceTimeModel) (C : ℝ≥0)
    (hB : ∀ i j : Fin 4, LipschitzOnWith C
      (fun z => B z (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) K)
    (z z' w : SpaceTimeModel) (hz : z ∈ K) (hz' : z' ∈ K)
    (δ : ℝ) (hδ : 0 ≤ δ) (hmove : dist z' z ≤ δ) (hW : ‖w‖^2 ≤ 3) :
    B z' w w-B z w w ≤ (48*(C:ℝ))*δ := by
  have hc : 0 ≤ (C : ℝ) := C.2
  have he (i j : Fin 4) :
      |(B z'-B z) (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)| ≤ (C:ℝ)*δ := by
    have h := (hB i j).dist_le_mul z' hz' z hz
    simp only [Real.dist_eq] at h
    simpa only [sub_apply] using h.trans (mul_le_mul_of_nonneg_left hmove hc)
  have hb := chronologyFrame_actualBilinearBound (B z'-B z)
    ((C:ℝ)*δ) (mul_nonneg hc hδ) he w w
  simp only [sub_apply] at hb
  have hp := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (show (0:ℝ) ≤ 16 by norm_num) (mul_nonneg hc hδ))
  have hs := le_abs_self (B z' w w-B z w w)
  nlinarith only [hb, hp, hs]

end EMClassification

/- Original checked-digest draft block: ACTUAL_SHIFTED_CONE_CLOSE -/
open Set
open scoped Manifold NNReal

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The inward shift preserves the original time orientation at its new
actual point. Both metrics are the original g, read in one fixed chart. -/
theorem chronologyActualShiftedCone
    (g : MetricField M) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ∀ x, g x (V x) (V x) < 0)
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ z w : SpaceTimeModel)
    (η ε K s₀ s : ℝ) (hη : η^2=1) (hε : 0 < ε)
    (C : ℝ≥0) (hK : 48*(C:ℝ) < K)
    (P : Set SpaceTimeModel)
    (hP : ∀ u ∈ P, z₀+L.symm u ∈ (extChartAt STModel p).target)
    (hclose : ∀ z' ∈ P, ∀ u v,
      |chronologyActualFrameMetric g p L z₀ z' u v-chronologyFlatForm u v| ≤
        (1/4)*‖u‖*‖v‖)
    (hcoeff : ∀ i j : Fin 4, LipschitzOnWith C
      (fun u => chronologyActualFrameMetric g p L z₀ u
        (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) P)
    (hz : z ∈ P)
    (hz' : z+chronologyPastShift ε K s₀ s • chronologyFixedTimeVector η ∈ P)
    (he : ∀ u ∈ P,
      chronologyActualFrameMetric g p L z₀ u (chronologyFixedTimeVector η)
        (chronologyFixedTimeVector η) < 0 ∧
      chronologyActualFrameMetric g p L z₀ u (chronologyFixedTimeVector η)
        (chronologyActualFrameDirection V p L z₀ u) < 0)
    (hτ : chronologyFixedTimeForm η w = 1)
    (hw : chronologyActualFrameMetric g p L z₀ z w w ≤ 0) :
    let z' := z+chronologyPastShift ε K s₀ s • chronologyFixedTimeVector η
    let w' := w+(K*(-chronologyPastShift ε K s₀ s)) • chronologyFixedTimeVector η
    let B := chronologyActualFrameMetric g p L z₀ z'
    B w' w' < 0 ∧ B w' (chronologyActualFrameDirection V p L z₀ z') < 0 := by
  let e := chronologyFixedTimeVector η
  let σ := chronologyPastShift ε K s₀ s
  let u := z+σ • e
  let a := K*(-σ)
  let B := chronologyActualFrameMetric g p L z₀
  have hσ : σ < 0 := chronologyPastShift_neg ε K s₀ s hε
  have hK₀ : 0 < K := lt_of_le_of_lt (mul_nonneg (by norm_num) C.2) hK
  have ha : 0 < a := mul_pos hK₀ (neg_pos.mpr hσ)
  have hn := (chronologyNearFrame_normalized_square_and_pair (B z) η hη
    (hclose z hz) w hτ hw).1
  have hp := chronologyNearFrame_shifted_pair (B u) η hη (hclose u hz') w hτ hn
  have hmove : dist u z ≤ -σ := by
    rw [dist_eq_norm]
    change ‖z+σ • e-z‖ ≤ -σ
    rw [add_sub_cancel_left, norm_smul, chronologyFixedTime_norm_eq η hη,
      Real.norm_eq_abs, abs_of_neg hσ, mul_one]
  have hloss := chronologyWritten_shiftLipschitzLoss B P C hcoeff z u w hz hz' (-σ)
    (neg_nonneg.mpr hσ.le) hmove hn
  let x := chronologyActualFramePoint p L z₀ u
  let J := chronologyActualFrameTangent p L z₀ u
  have hsym (r t : SpaceTimeModel) : B u r t = B u t r := by
    obtain ⟨A,hA⟩ := hL x
    change g x (J r) (J t) = g x (J t) (J r)
    rw [hA (J r) (J t), hA (J t) (J r)]
    apply congrArg₂ (fun a b : ℝ => a+b)
    · exact congrArg (fun a : ℝ => -a) (mul_comm _ _)
    · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have htilt : B u (w+a • e) (w+a • e) < 0 :=
    chronologyWrittenTilt_timelike (B z) (B u) w e (-σ) (48*(C:ℝ)) K
      (neg_pos.mpr hσ) hK₀ hK hw hloss hp (he u hz').1.le (hsym e w)
  have hinzu : B u (w+a • e) e < 0 := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hh := mul_neg_of_pos_of_neg ha (he u hz').1
    linarith [hp]
  have hEV : g x (J e) (V x) < 0 :=
    ((chronologyActualFrame_coneReadback g V p L z₀ u e (hP u hz')).mpr (he u hz')).2
  have hFV : g x (J (w+a • e)) (V x) < 0 :=
    chronologyActual_commonTimeDirection g hL x (J e) (V x) (J (w+a • e))
      (he u hz').1 (hV x) htilt hEV hinzu
  change B u (w+a • e) (w+a • e) < 0 ∧
    B u (w+a • e) (chronologyActualFrameDirection V p L z₀ u) < 0
  refine ⟨htilt, ?_⟩
  rw [chronologyActualFrameMetric_eval, chronologyActualFrameDirection_readback V p L z₀ u (hP u hz')]
  exact hFV

end EMClassification

/- Original checked-digest draft block: ACTUAL_TERMINAL_SHIFT_LEG -/
open Set
open scoped Manifold NNReal

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Realize the shifted normalized leg as one original TimelikePiece.
The neighborhood is the single actual center neighborhood and the shape
is unchanged except for the explicit backwards time shift. -/
theorem chronologyActualTerminalShift_leg
    (g : MetricField M) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ∀ x, g x (V x) (V x) < 0)
    (p : M) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (η r ε a b : ℝ) (hη : η^2=1) (hε : 0 < ε) (hεr : ε ≤ r/2) (hab : a<b)
    (C : ℝ≥0)
    (P : Set SpaceTimeModel) (hPdef : P = Metric.closedBall 0 r)
    (hP : ∀ u ∈ P, z₀+L.symm u ∈ (extChartAt STModel p).target)
    (hclose : ∀ z' ∈ P, ∀ u v,
      |chronologyActualFrameMetric g p L z₀ z' u v-chronologyFlatForm u v| ≤
        (1/4)*‖u‖*‖v‖)
    (hcoeff : ∀ i j : Fin 4, LipschitzOnWith C
      (fun u => chronologyActualFrameMetric g p L z₀ u
        (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) P)
    (he : ∀ u ∈ P,
      chronologyActualFrameMetric g p L z₀ u (chronologyFixedTimeVector η)
        (chronologyFixedTimeVector η) < 0 ∧
      chronologyActualFrameMetric g p L z₀ u (chronologyFixedTimeVector η)
        (chronologyActualFrameDirection V p L z₀ u) < 0)
    (c w : ℝ → SpaceTimeModel) (hc : ContinuousOn c (Icc a b))
    (hbox : ∀ s ∈ Icc a b, ‖c s‖ ≤ r/2)
    (hder : ∀ s ∈ Ioo a b, HasDerivAt c (w s) s)
    (htime : ∀ s ∈ Ioo a b, chronologyFixedTimeForm η (w s) = 1)
    (hcausal : ∀ s ∈ Ioo a b, chronologyActualFrameMetric g p L z₀
      (c s) (w s) (w s) ≤ 0) :
    let K := 48*(C:ℝ)+1
    let e := chronologyFixedTimeVector η
    let u := fun s => c s+chronologyPastShift ε K a s • e
    TimelikePiece g V (chronologyActualFramePoint p L z₀ (u a))
      (chronologyActualFramePoint p L z₀ (u b)) := by
  let K := 48*(C:ℝ)+1
  let e := chronologyFixedTimeVector η
  let σ := chronologyPastShift ε K a
  let u := fun s => c s+σ s • e
  let W := fun s => w s+(K*(-σ s)) • e
  have hnC : 0 ≤ (C:ℝ) := C.2
  have hK : 48*(C:ℝ) < K := by dsimp [K]; linarith
  have hK0 : 0 ≤ K := by dsimp [K]; linarith
  have he1 : ‖e‖ = 1 := chronologyFixedTime_norm_eq η hη
  have hcP (s : ℝ) (hs : s ∈ Icc a b) : c s ∈ P := by
    rw [hPdef,Metric.mem_closedBall,dist_zero_right]
    linarith [hbox s hs]
  have huP (s : ℝ) (hs : s ∈ Icc a b) : u s ∈ P := by
    rw [hPdef,Metric.mem_closedBall,dist_zero_right]
    have hσ := chronologyPastShift_abs_le ε K a s hε.le hK0 hs.1
    have h := norm_add_le (c s) (σ s • e)
    rw [norm_smul,Real.norm_eq_abs,he1,mul_one] at h
    exact h.trans (by linarith only [hbox s hs,hσ,hεr])
  have huc : ContinuousOn u (Icc a b) := by
    have hh : Continuous σ := by unfold σ chronologyPastShift; fun_prop
    exact hc.add ((hh.smul continuous_const).continuousOn)
  let T : ℝ → ℝ := fun t => a+(b-a)*t
  have hTC : Continuous T := continuous_const.add (continuous_const.mul continuous_id)
  have hT (t : ℝ) : HasDerivAt T (b-a) t := by
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (b-a)
    have hA : HasFDerivAt (fun s : ℝ => a+A s) A t := A.hasFDerivAt.const_add a
    have hA₁ : A (1 : ℝ) = b-a := ContinuousLinearMap.toSpanSingleton_apply_one ℝ (b-a)
    have hshape (s : ℝ) : A s = (b-a)*s := by
      change s*(b-a)=(b-a)*s
      exact mul_comm _ _
    change HasDerivAt (fun s : ℝ => a+(b-a)*s) (b-a) t
    set_option backward.isDefEq.respectTransparency false in
      simpa only [hA₁,hshape] using hA.hasDerivAt
  have hTI : MapsTo T (Icc (0:ℝ) 1) (Icc a b) := by
    intro t ht
    change a ≤ T t ∧ T t ≤ b
    dsimp [T]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) ht.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr ht.2)]⟩
  have hTo (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : T t ∈ Ioo a b := by
    change a < T t ∧ T t < b
    dsimp [T]
    exact ⟨by nlinarith [mul_pos (sub_pos.mpr hab) ht.1],
      by nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht.2)]⟩
  have huD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (u ∘ T) ((b-a) • W (T t)) t := by
    have hh := chronologyActualShiftedChartJet c e (w (T t)) ε K a (T t)
      (hder (T t) (hTo t ht))
    exact hh.scomp t (hT t)
  have hvD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    chronologyActualShiftedCone g hL V hV p L z₀ (c (T t)) (w (T t))
      η ε K a (T t) hη hε C hK P hP hclose hcoeff
      (hcP (T t) (Ioo_subset_Icc_self (hTo t ht)))
      (huP (T t) (Ioo_subset_Icc_self (hTo t ht))) he
      (htime (T t) (hTo t ht)) (hcausal (T t) (hTo t ht))
  have hp := chronologyActualFrame_timelikePiece g V p L z₀ (u ∘ T)
    (fun t => (b-a) • W (T t)) (huc.comp hTC.continuousOn hTI)
    (fun t ht => hP (u (T t)) (huP (T t) (hTI ht))) huD
    (fun t ht => chronologyWrittenCone_positiveScale _ _ _ _ (sub_pos.mpr hab) (hvD t ht))
  have hTa : T 0 = a := by simp [T]
  have hTb : T 1 = b := by dsimp [T]; ring
  simpa only [Function.comp_apply,hTa,hTb] using hp

end EMClassification

/- Original checked-digest draft block: AFFINE_CHORD_BUFFER -/
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A change of the second endpoint by Δ changes the normalized true
chord by exactly ‖Δ‖ divided by its actual positive time separation. -/
theorem chronologyChord_endpointChange
    (u v Δ : E) (d : ℝ) (hd : 0 < d) :
    dist (d⁻¹ • (v+Δ-u)) (d⁻¹ • (v-u)) = d⁻¹*‖Δ‖ := by
  rw [dist_eq_norm, ← smul_sub]
  have h : v+Δ-u-(v-u) = Δ := by abel
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]

/-- The positive forward displacement from the shifted endpoint −d e
to a nearby point v is in the normalized cone around e up to this exact
buffer. -/
theorem chronologyChord_finalBuffer (e v : E) (d : ℝ) (hd : 0 < d) :
    dist (d⁻¹ • (v-(-d) • e)) e = d⁻¹*‖v‖ := by
  have h : d⁻¹ • ((0:E)-(-d) • e) = e := by
    rw [zero_sub,neg_smul,neg_neg,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hh := chronologyChord_endpointChange ((-d) • e) (0:E) v d hd
  rw [zero_add,h] at hh
  exact hh

end EMClassification

/- Original checked-digest draft block: ACTUAL_START_CHORD_BUFFER -/
open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The initial strict chord can end at all sufficiently small perturbations
of the selected interior event, using the actual incoming secants. This
is the slack consumed by the past shift, not chronology openness itself. -/
theorem chronologyActualStartChordBuffer
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (O : Set SpaceTimeModel) (hO : IsOpen O)
    (hmap : ∀ z ∈ O, z₀+L.symm z ∈ (extChartAt STModel p).target)
    (c : ℝ → SpaceTimeModel) (a a₀ : ℝ) (ha : a₀<a) (w : SpaceTimeModel)
    (hd : HasDerivAt c w a)
    (hco : ContinuousOn (chronologyActualFrameDirection V p L z₀) O)
    (hB : ∀ i j : Fin 4, ContinuousOn
      (fun z => chronologyActualFrameMetric g p L z₀ z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) O)
    (hca : c a ∈ O)
    (hw : chronologyActualFrameMetric g p L z₀ (c a) w w < 0 ∧
      chronologyActualFrameMetric g p L z₀ (c a) w
        (chronologyActualFrameDirection V p L z₀ (c a)) < 0) :
    ∃ t ∈ Ioo a₀ a, ∃ ρ > 0, ∀ Δ, ‖Δ‖ < ρ →
      TimelikePiece g V (chronologyActualFramePoint p L z₀ (c t))
        (chronologyActualFramePoint p L z₀ (c a+Δ)) := by
  let B := chronologyActualFrameMetric g p L z₀
  let v := chronologyActualFrameDirection V p L z₀
  let S := {y : SpaceTimeModel × SpaceTimeModel | y.1 ∈ O ∧
    B y.1 y.2 y.2 < 0 ∧ B y.1 y.2 (v y.1) < 0}
  have hS : IsOpen S := chronologyWrittenStrictCone_open B v O hO hco hB
  have haS : (c a,w) ∈ S := ⟨hca,hw⟩
  obtain ⟨R,hR,hbox⟩ := chronologyWrittenOpen_rectangular hS haS
  obtain ⟨t,ht,htc,htw⟩ := chronologyActualIncomingSecant c a a₀ w ha hd (R/2)
    (by linarith)
  let d := a-t
  have hd₀ : 0 < d := sub_pos.mpr ht.2
  let ρ := min (R/2) (d*(R/2))
  have hρ : 0 < ρ := lt_min (by linarith) (mul_pos hd₀ (by linarith))
  refine ⟨t,ht,ρ,hρ,?_⟩
  intro Δ hΔ
  have hΔ₁ : ‖Δ‖ < R/2 := hΔ.trans_le (min_le_left _ _)
  have hΔ₂ : ‖Δ‖ < d*(R/2) := hΔ.trans_le (min_le_right _ _)
  let e := d⁻¹ • (c a+Δ-c t)
  let e₀ := d⁻¹ • (c a-c t)
  have hen : dist e e₀ < R/2 := by
    have hh := chronologyChord_endpointChange (c t) (c a) Δ d hd₀
    change dist e e₀ = d⁻¹*‖Δ‖ at hh
    rw [hh]
    have h := mul_lt_mul_of_pos_left hΔ₂ (inv_pos.mpr hd₀)
    rwa [← mul_assoc,inv_mul_cancel₀ hd₀.ne',one_mul] at h
  have hev : e ∈ Metric.ball w R := by
    change dist e w < R
    have hh := dist_triangle e e₀ w
    change dist e₀ w < R/2 at htw
    linarith
  have htP : c t ∈ Metric.ball (c a) R := by
    exact htc.trans (by linarith)
  have haP : c a+Δ ∈ Metric.ball (c a) R := by
    change dist (c a+Δ) (c a) < R
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hΔ₁.trans (by linarith)
  have hm : ∀ z ∈ Metric.ball (c a) R, z₀+L.symm z ∈ (extChartAt STModel p).target :=
    fun z hz => hmap z (hbox z hz e hev).1
  have heq : d • e = c a+Δ-c t := by
    dsimp [e]
    rw [smul_smul,mul_inv_cancel₀ hd₀.ne',one_smul]
  apply chronologyActualFrame_chord g V p L z₀ (Metric.ball (c a) R)
    (convex_ball _ _) hm (c t) (c a+Δ) htP haP
  intro z hz
  rw [← heq]
  exact chronologyWrittenCone_positiveScale (B z) (v z) e d hd₀ (hbox z hz e hev).2

end EMClassification

/- Original checked-digest draft block: ACTUAL_FINAL_CHORD_BUFFER -/
open Set
open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- All endpoints in a true open ball about the actual q are reachable
from its actual shifted coordinate (−δ)e. Strictness uses the fixed
future e at q; no endpoint derivative of the original leg is used. -/
theorem chronologyActualFinalChordBuffer
    (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (z₀ : SpaceTimeModel)
    (O : Set SpaceTimeModel) (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (hmap : ∀ z ∈ O, z₀+L.symm z ∈ (extChartAt STModel p).target)
    (e : SpaceTimeModel) (he1 : ‖e‖=1)
    (hv : ContinuousOn (chronologyActualFrameDirection V p L z₀) O)
    (hB : ∀ i j : Fin 4, ContinuousOn
      (fun z => chronologyActualFrameMetric g p L z₀ z
        (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) O)
    (he : chronologyActualFrameMetric g p L z₀ 0 e e < 0 ∧
      chronologyActualFrameMetric g p L z₀ 0 e (chronologyActualFrameDirection V p L z₀ 0) < 0) :
    ∃ R > 0, ∀ δ ∈ Ioo (0 : ℝ) R, ∃ d > 0,
      ∀ y ∈ Metric.ball (0 : SpaceTimeModel) d,
        TimelikePiece g V (chronologyActualFramePoint p L z₀ ((-δ) • e))
          (chronologyActualFramePoint p L z₀ y) := by
  let B := chronologyActualFrameMetric g p L z₀
  let v := chronologyActualFrameDirection V p L z₀
  let S := {y : SpaceTimeModel × SpaceTimeModel | y.1 ∈ O ∧
    B y.1 y.2 y.2 < 0 ∧ B y.1 y.2 (v y.1) < 0}
  have hS : IsOpen S := chronologyWrittenStrictCone_open B v O hO hv hB
  have hse : (0,e) ∈ S := ⟨hO₀,he⟩
  obtain ⟨R,hR,hbox⟩ := chronologyWrittenOpen_rectangular hS hse
  refine ⟨R,hR,?_⟩
  intro δ hδ
  let d := min R (δ*R)
  have hδ0 := hδ.1
  have hd : 0 < d := lt_min hR (mul_pos hδ0 hR)
  refine ⟨d,hd,?_⟩
  intro y hy
  let u := (-δ) • e
  let W := δ⁻¹ • (y-u)
  have hyn : ‖y‖ < d := by simpa only [Metric.mem_ball,dist_zero_right] using hy
  have hWP : W ∈ Metric.ball e R := by
    change dist W e < R
    have hh := chronologyChord_finalBuffer e y δ hδ0
    change dist W e = δ⁻¹*‖y‖ at hh
    rw [hh]
    have h := mul_lt_mul_of_pos_left (hyn.trans_le (min_le_right R (δ*R)))
      (inv_pos.mpr hδ0)
    rwa [← mul_assoc,inv_mul_cancel₀ hδ0.ne',one_mul] at h
  have huy : u ∈ Metric.ball (0 : SpaceTimeModel) R := by
    rw [Metric.mem_ball,dist_zero_right]
    change ‖(-δ) • e‖ < R
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hδ0,he1,mul_one]
    exact hδ.2
  have hyR : y ∈ Metric.ball (0 : SpaceTimeModel) R := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hyn.trans_le (min_le_left R (δ*R))
  have hm : ∀ z ∈ Metric.ball (0 : SpaceTimeModel) R,
      z₀+L.symm z ∈ (extChartAt STModel p).target :=
    fun z hz => hmap z (hbox z hz W hWP).1
  have hdisp : δ • W = y-u := by
    dsimp [W]
    rw [smul_smul,mul_inv_cancel₀ hδ0.ne',one_smul]
  apply chronologyActualFrame_chord g V p L z₀ (Metric.ball (0:SpaceTimeModel) R)
    (convex_ball _ _) hm u y huy hyR
  intro z hz
  rw [← hdisp]
  exact chronologyWrittenCone_positiveScale (B z) (v z) W δ hδ0 (hbox z hz W hWP).2

end EMClassification

#print axioms EMClassification.chronologyWrittenTilt_timelike
#print axioms EMClassification.chronologyWritten_shiftLipschitzLoss
#print axioms EMClassification.chronologyActualShiftedCone
#print axioms EMClassification.chronologyActualTerminalShift_leg
#print axioms EMClassification.chronologyChord_endpointChange
#print axioms EMClassification.chronologyChord_finalBuffer
#print axioms EMClassification.chronologyActualStartChordBuffer
#print axioms EMClassification.chronologyActualFinalChordBuffer
