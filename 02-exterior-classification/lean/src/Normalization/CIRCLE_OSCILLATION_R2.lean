import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The C30R L580–589 circle oscillation estimate for the real
Maxwell potential reconstructed on the same transverse graph.
This bounds the actual signed circulation, not a sum of unrelated
electric and magnetic charges. -/
namespace EMClassification
open Set Filter MeasureTheory
noncomputable section
set_option maxRecDepth 3700
set_option maxHeartbeats 2900000

theorem original_circle_cauchy_square (g : ℝ→ℝ) (L : ℝ) (hL : 0<L)
    (h : ContinuousOn g (Icc 0 L)) :
    (∫t in (0:ℝ)..L,g t)^2≤L*(∫t in (0:ℝ)..L,(g t)^2) := by
  let m := ∫t in (0:ℝ)..L,g t
  let c := m/L
  have hI : IntervalIntegrable g volume 0 L := h.intervalIntegrable_of_Icc hL.le
  have h2 : IntervalIntegrable (fun t=>g t^2) volume 0 L := (h.pow 2).intervalIntegrable_of_Icc hL.le
  have D : IntervalIntegrable (fun t=>(2*c)*g t) volume 0 L := hI.const_mul _
  have Q : IntervalIntegrable (fun _:ℝ=>c^2) volume 0 L := intervalIntegrable_const
  have P : 0≤∫t in (0:ℝ)..L,(g t-c)^2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _=>sq_nonneg _)
  have eq (t : ℝ) : (g t-c)^2=(g t)^2-(2*c)*g t+c^2 := by ring
  simp_rw [eq] at P
  rw [intervalIntegral.integral_add (h2.sub D) Q,intervalIntegral.integral_sub h2 D,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at P
  change 0≤(∫t in (0:ℝ)..L,(g t)^2)-(2*c)*m+L*c^2 at P
  have E : (2*c)*m-L*c^2=m^2/L := by unfold c;field_simp [hL.ne'];ring
  have A : m^2/L≤∫t in (0:ℝ)..L,(g t)^2 := by linarith only [P,E]
  exact ((div_le_iff₀ hL).mp A).trans_eq (by ring)

theorem original_twist_circle_oscillation (Φ dΦ : ℝ→ℂ) (L : ℝ) (hL : 0<L)
    (cΦ : ContinuousOn Φ (Icc 0 L)) (cd : ContinuousOn dΦ (Icc 0 L))
    (hΦ : ∀t∈Ioo (0:ℝ) L,HasDerivAt Φ (dΦ t) t) :
    |∫t in (0:ℝ)..L,2*(star (Φ t-Φ 0)*dΦ t).im|≤
      (2*L)*(∫t in (0:ℝ)..L,‖dΦ t‖^2) := by
  let J := fun t=> 2*(star (Φ t-Φ 0)*dΦ t).im
  let A := ∫t in (0:ℝ)..L,‖dΦ t‖
  have Int : IntervalIntegrable (fun t=>‖dΦ t‖) volume 0 L := cd.norm.intervalIntegrable_of_Icc hL.le
  have cJ : ContinuousOn J (Icc 0 L) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn ((cΦ.sub continuousOn_const).star.mul cd))
  have Ja : IntervalIntegrable J volume 0 L := cJ.intervalIntegrable_of_Icc hL.le
  have disp (t : ℝ) (ht : t∈Icc (0:ℝ) L) : ‖Φ t-Φ 0‖≤A := by
    have i : Icc (0:ℝ) t⊆Icc (0:ℝ) L := fun r hr=>⟨hr.1,hr.2.trans ht.2⟩
    have j : Ioo (0:ℝ) t⊆Ioo (0:ℝ) L := fun r hr=>⟨hr.1,hr.2.trans_le ht.2⟩
    have N := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (cΦ.mono i)
      (fun r hr=>hΦ r (j hr)) ((cd.mono i).intervalIntegrable_of_Icc ht.1)
    rw [←N]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) Int)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) L) : |J t|≤(2*A)*‖dΦ t‖ := by
    unfold J
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have a : |(star (Φ t-Φ 0)*dΦ t).im|≤‖Φ t-Φ 0‖*‖dΦ t‖ := by
      simpa only [norm_mul,norm_star] using Complex.abs_im_le_norm (star (Φ t-Φ 0)*dΦ t)
    exact (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right (disp t ht) (norm_nonneg _)))
      (by norm_num : 0≤(2:ℝ))).trans_eq (by ring)
  have G : |∫t in (0:ℝ)..L,J t|≤(2*A)*A := by
    have I := intervalIntegral.integral_mono_on hL.le Ja.abs (Int.const_mul (2*A)) bound
    rw [intervalIntegral.integral_const_mul] at I
    have Z : |∫t in (0:ℝ)..L,J t|≤∫t in (0:ℝ)..L,|J t| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm hL.le (f:=J))
    exact Z.trans I
  have H := mul_le_mul_of_nonneg_left (original_circle_cauchy_square (fun t=>‖dΦ t‖) L hL cd.norm)
    (by norm_num : 0≤(2:ℝ))
  change |∫t in (0:ℝ)..L,J t|≤_
  exact G.trans (by change 2*A^2≤2*(L*(∫ t in (0:ℝ)..L,‖dΦ t‖^2)) at H; nlinarith only [H])

end
end EMClassification
#print axioms EMClassification.original_circle_cauchy_square
#print axioms EMClassification.original_twist_circle_oscillation
