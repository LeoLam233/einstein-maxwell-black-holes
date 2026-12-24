import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth saturation of trial heights. It equals the identity
on the smaller true strip, and no clipping modifies the selected
physical solution or any of its derivatives on that strip. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 3700

def smoothHeightSlope : ContDiffBump (0:ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def smoothHeightSat (s : ℝ) : ℝ := ∫t in (0:ℝ)..s,smoothHeightSlope t

theorem smoothHeightSat_hasDerivAt (s : ℝ) : HasDerivAt smoothHeightSat (smoothHeightSlope s) s := by
  have c : Continuous (smoothHeightSlope : ℝ→ℝ) := (smoothHeightSlope.contDiff (n:=1)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    (c.continuousOn.stronglyMeasurableAtFilter isOpen_univ s (by simp)) c.continuousAt

theorem smoothHeightSat_contDiff_two : ContDiff ℝ (1+1) smoothHeightSat := by
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun s=>(smoothHeightSat_hasDerivAt s).differentiableAt, (by decide : (1:ℕ∞ω)≠ω).elim,?_⟩
  have eq : deriv smoothHeightSat=(smoothHeightSlope : ℝ→ℝ) :=
    funext (fun s=>(smoothHeightSat_hasDerivAt s).deriv)
  rw [eq]
  exact smoothHeightSlope.contDiff

theorem smoothHeightSat_eq_on_small_strip (s : ℝ) (h : |s|≤1/4) :
    smoothHeightSat s=s := by
  unfold smoothHeightSat
  have q (t : ℝ) (ht : t∈uIcc (0:ℝ) s) : |t|≤1/4 := by
    have H := abs_le.mp h
    have c : -(1/4:ℝ)≤min 0 s := le_min (by norm_num) H.1
    have d : max 0 s≤1/4 := max_le (by norm_num) H.2
    exact abs_le.mpr ⟨c.trans ht.1,ht.2.trans d⟩
  calc
    _ = ∫t in (0:ℝ)..s,(1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply smoothHeightSlope.one_of_mem_closedBall
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,smoothHeightSlope] using q t ht
    _ = _ := by simp [intervalIntegral.integral_const]

theorem smoothHeightSat_zero : smoothHeightSat 0=0 := by simp [smoothHeightSat]

theorem smoothHeightSat_difference (s t : ℝ) (h : s≤t) :
    0≤smoothHeightSat t-smoothHeightSat s ∧ smoothHeightSat t-smoothHeightSat s≤t-s := by
  have c : Continuous (smoothHeightSlope : ℝ→ℝ) := (smoothHeightSlope.contDiff (n:=1)).continuous
  have i := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable 0 s) (c.intervalIntegrable s t)
  have eq : smoothHeightSat t-smoothHeightSat s=(∫u in s..t,smoothHeightSlope u) := by
    unfold smoothHeightSat
    linarith only [i]
  rw [eq]
  refine ⟨intervalIntegral.integral_nonneg h (fun _ _=>smoothHeightSlope.nonneg),?_⟩
  have v := intervalIntegral.integral_mono_on (μ:=volume) h (c.intervalIntegrable s t)
    (intervalIntegrable_const (c:=(1:ℝ))) (fun _ _=>smoothHeightSlope.le_one)
  simpa [intervalIntegral.integral_const] using v

theorem smoothHeightSat_nonexpansive (s t : ℝ) :
    |smoothHeightSat s-smoothHeightSat t|≤|s-t| := by
  rcases le_total t s with h | h
  · obtain ⟨pos,b⟩ := smoothHeightSat_difference t s h
    rw [abs_of_nonneg pos,abs_of_nonneg (sub_nonneg.mpr h)]
    exact b
  · rw [abs_sub_comm (smoothHeightSat s),abs_sub_comm s]
    obtain ⟨pos,b⟩ := smoothHeightSat_difference s t h
    rw [abs_of_nonneg pos,abs_of_nonneg (sub_nonneg.mpr h)]
    exact b

theorem smoothHeightSat_cutoff_bound (s : ℝ) : |smoothHeightSat s|≤1/2 := by
  have c : Continuous (smoothHeightSlope : ℝ→ℝ) := (smoothHeightSlope.contDiff (n:=1)).continuous
  have bracket (t : ℝ) (ht : |t|≤1/2) : |smoothHeightSat t|≤1/2 := by
    have v := smoothHeightSat_nonexpansive t 0
    simp only [smoothHeightSat_zero,sub_zero] at v
    exact v.trans ht
  by_cases h : |s|≤1/2
  · exact bracket s h
  · have f : s< -(1/2:ℝ) ∨ (1/2:ℝ)<s := by
      by_contra! neg
      exact h (abs_le.mpr neg)
    obtain d|d := f
    · have z : (∫t in s..(-(1/2:ℝ)),smoothHeightSlope t)=0 := by
        calc
          _ = ∫t in s..(-(1/2:ℝ)),(0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have v : t≤ -(1/2:ℝ) := (uIcc_of_le d.le ▸ ht).2
            apply smoothHeightSlope.zero_of_le_dist
            change (1/2:ℝ)≤dist t 0
            rw [Real.dist_eq,sub_zero,abs_of_nonpos (by linarith only [v])]
            linarith only [v]
          _ = 0 := intervalIntegral.integral_zero
      have eq := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable 0 s)
        (c.intervalIntegrable s (-(1/2:ℝ)))
      rw [z,add_zero] at eq
      change smoothHeightSat s=smoothHeightSat (-(1/2:ℝ)) at eq
      rw [eq]
      exact bracket (-(1/2:ℝ)) (by norm_num)
    · have z : (∫t in (1/2:ℝ)..s,smoothHeightSlope t)=0 := by
        calc
          _ = ∫t in (1/2:ℝ)..s,(0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            have v : (1/2:ℝ)≤t := (uIcc_of_le d.le ▸ ht).1
            apply smoothHeightSlope.zero_of_le_dist
            change (1/2:ℝ)≤dist t 0
            rw [Real.dist_eq,sub_zero,abs_of_nonneg (by linarith only [v])]
            exact v
          _ = 0 := intervalIntegral.integral_zero
      have eq := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable 0 (1/2))
        (c.intervalIntegrable (1/2) s)
      rw [z,add_zero] at eq
      change smoothHeightSat (1/2)=smoothHeightSat s at eq
      rw [←eq]
      exact bracket (1/2) (by norm_num)

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.smoothHeightSat_hasDerivAt
#print axioms EMClassification.RadialLiftIVP.smoothHeightSat_eq_on_small_strip
#print axioms EMClassification.RadialLiftIVP.smoothHeightSat_nonexpansive
#print axioms EMClassification.RadialLiftIVP.smoothHeightSat_cutoff_bound
