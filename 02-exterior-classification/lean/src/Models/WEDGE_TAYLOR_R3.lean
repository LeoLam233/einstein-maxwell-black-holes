import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Quantitative continuation estimate for the actual transverse
gap and gradient in C30R L1014–1029. Use a compact-interval maximum
and short-row absorption instead of a Grönwall library interface. -/
namespace EMClassification
open Set Filter MeasureTheory
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 2600000

theorem original_wedge_interval_motion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q F : ℝ→E) (t C : ℝ) (ht : 0≤t)
    (hq : ContinuousOn q (Icc 0 t)) (hF : ContinuousOn F (Icc 0 t))
    (eq : ∀r∈Ioo (0:ℝ) t,HasDerivAt q (F r) r)
    (bound : ∀r∈Icc (0:ℝ) t,‖F r‖≤C) :
    ‖q t-q 0‖≤t*C := by
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hq eq (hF.intervalIntegrable_of_Icc ht)
  rw [←J]
  have I : IntervalIntegrable (fun r=>‖F r‖) volume 0 t := (hF.norm).intervalIntegrable_of_Icc ht
  calc
    ‖∫r in (0:ℝ)..t,F r‖ ≤ ∫r in (0:ℝ)..t,‖F r‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫_ in (0:ℝ)..t,C := intervalIntegral.integral_mono_on ht I (intervalIntegrable_const (c:=C)) bound
    _ = t*C := by simp [intervalIntegral.integral_const,smul_eq_mul]

theorem original_wedge_taylor_short_segment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (d : ℝ→ℝ) (P F : ℝ→E) (e : E→L[ℝ]ℝ) (C L : ℝ)
    (hC : 0≤C) (hL : 0≤L) (small : 2*(1+C)*L≤1) (he : ‖e‖≤1)
    (cd : ContinuousOn d (Icc 0 L)) (cp : ContinuousOn P (Icc 0 L))
    (cf : ContinuousOn F (Icc 0 L))
    (hd : ∀r∈Ioo (0:ℝ) L,HasDerivAt d (e (P r)) r)
    (hp : ∀r∈Ioo (0:ℝ) L,HasDerivAt P (F r) r)
    (bound : ∀r∈Icc (0:ℝ) L,‖F r‖≤C*(|d r|+‖P r‖)) :
    ∀t∈Icc (0:ℝ) L,
      ‖P t-P 0‖≤2*C*(|d 0|+‖P 0‖)*t ∧
      |d t-d 0-t*e (P 0)|≤2*C*(|d 0|+‖P 0‖)*t^2 := by
  let p := fun r=>|d r|+‖P r‖
  let m := p 0
  obtain ⟨t₀,h₀,M⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) L).Nonempty from ⟨0,le_rfl,hL⟩) (cd.abs.add cp.norm)
  let B := p t₀
  have b0 : 0≤B := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have cb (r : ℝ) (hr : r∈Icc (0:ℝ) L) : p r≤B := M hr
  have eB (r : ℝ) (hr : r∈Icc (0:ℝ) L) : ‖e (P r)‖≤B := by
    calc
      _ ≤ ‖e‖*‖P r‖ := e.le_opNorm _
      _ ≤ 1*‖P r‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ ≤ B := by have H := cb r hr; dsimp [p] at H; linarith only [H,abs_nonneg (d r)]
  have motion (t : ℝ) (ht : t∈Icc (0:ℝ) L) :
      |d t-d 0|≤t*B ∧ ‖P t-P 0‖≤t*(C*B) := by
    have i : Icc (0:ℝ) t⊆Icc (0:ℝ) L := fun r hr=>⟨hr.1,hr.2.trans ht.2⟩
    have j : Ioo (0:ℝ) t⊆Ioo (0:ℝ) L := fun r hr=>⟨hr.1,hr.2.trans_le ht.2⟩
    constructor
    · rw [←Real.norm_eq_abs]
      exact original_wedge_interval_motion d (fun r=>e (P r)) t B ht.1 (cd.mono i)
        (((e.continuous.comp_continuousOn cp)).mono i) (fun r hr=>hd r (j hr)) (fun r hr=>eB r (i hr))
    · exact original_wedge_interval_motion P F t (C*B) ht.1 (cp.mono i) (cf.mono i)
        (fun r hr=>hp r (j hr)) (fun r hr=>(bound r (i hr)).trans (mul_le_mul_of_nonneg_left (cb r (i hr)) hC))
  have Bm : B≤2*m := by
    obtain ⟨a,b⟩ := motion t₀ h₀
    have eq₁ : d t₀=(d t₀-d 0)+d 0 := by ring
    have eq₂ : P t₀=(P t₀-P 0)+P 0 := by abel
    have dB : |d t₀|≤|d t₀-d 0|+|d 0| := by nth_rw 1 [eq₁]; exact abs_add_le _ _
    have pB : ‖P t₀‖≤‖P t₀-P 0‖+‖P 0‖ := by nth_rw 1 [eq₂]; exact norm_add_le _ _
    have H : B≤m+(1+C)*t₀*B := by
      dsimp only [B,m,p]
      nlinarith only [dB,pB,a,b]
    have T : (1+C)*t₀≤1/2 := by
      have t := mul_le_mul_of_nonneg_left h₀.2 (show 0≤1+C by linarith only [hC])
      linarith only [t,small]
    linarith only [H,mul_le_mul_of_nonneg_right T b0]
  have W (t : ℝ) (ht : t∈Icc (0:ℝ) L) : ‖P t-P 0‖≤2*C*m*t := by
    refine (motion t ht).2.trans ?_
    have H := mul_le_mul_of_nonneg_left Bm (mul_nonneg ht.1 hC)
    nlinarith only [H]
  intro t ht
  refine ⟨W t ht,?_⟩
  let q := fun r=>d r-r*e (P 0)
  let f := fun r=>e (P r-P 0)
  have hs : Icc (0:ℝ) t⊆Icc (0:ℝ) L := fun r hr=>⟨hr.1,hr.2.trans ht.2⟩
  have qh : ContinuousOn q (Icc (0:ℝ) t) := (cd.mono hs).sub (continuous_id.mul continuous_const).continuousOn
  have fh : ContinuousOn f (Icc (0:ℝ) t) := e.continuous.comp_continuousOn ((cp.mono hs).sub continuousOn_const)
  have m0 : 0≤m := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have H := original_wedge_interval_motion q f t (2*C*m*t) ht.1 qh fh
    (fun r hr=>by
      have D := (hd r ⟨hr.1,hr.2.trans_le ht.2⟩).sub
        ((hasDerivAt_id' r).mul_const (e (P 0)))
      change HasDerivAt q _ r at D
      simpa only [one_mul,map_sub,f] using D)
    (fun r hr=>by
      calc
        ‖f r‖ ≤ ‖e‖*‖P r-P 0‖ := e.le_opNorm _
        _ ≤ 1*‖P r-P 0‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ ≤ 2*C*m*r := by simpa only [one_mul] using W r (hs hr)
        _ ≤ 2*C*m*t := mul_le_mul_of_nonneg_left hr.2 (by positivity))
  rw [Real.norm_eq_abs] at H
  dsimp [q] at H
  rw [zero_mul,sub_zero,sub_right_comm] at H
  nlinarith only [H]

end
end EMClassification
#print axioms EMClassification.original_wedge_interval_motion
#print axioms EMClassification.original_wedge_taylor_short_segment
