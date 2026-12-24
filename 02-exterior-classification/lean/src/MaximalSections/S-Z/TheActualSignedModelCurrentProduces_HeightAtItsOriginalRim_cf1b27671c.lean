import C30RTod5TheSameSignedRoundedEndAdmitsAStrictSmoothRadialBarrierWithItsActualPhysicalFluxR2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
noncomputable section
set_option autoImplicit false

/-- Integrate the actual signed height slope, fixing a *real reference rim*
of the rounded model. Its exact physical pressure and radial current are
retained on both copies. The integral is even in the original signed
radial coordinate, smooth through the physical seam, and its height
oscillation is paid by the very same coefficient and current bounds. -/
theorem c30rTod5_the_actual_signed_rounded_current_constructs_one_smooth_even_spacelike_height_with_its_original_rim_value
    (R ref B : ℝ) (R₀ : 0<R) (refR : ref∈Ioo (-R) R)
    (a d q : ℝ→ℝ)
    (aC : ContDiffOn ℝ ∞ a (Ioo (-R) R)) (dC : ContDiffOn ℝ ∞ d (Ioo (-R) R))
    (qC : ContDiffOn ℝ ∞ q (Ioo (-R) R))
    (a₀ : ∀ x∈Ioo (-R) R,0<a x) (d₀ : ∀ x∈Ioo (-R) R,0≤d x)
    (ea : ∀ x∈Ioo (-R) R,a (-x)=a x) (ed : ∀ x∈Ioo (-R) R,d (-x)=d x)
    (eq : ∀ x∈Ioo (-R) R,q (-x)= -q x) :
    ∃ h : ℝ→ℝ, ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧ h ref=B ∧
      (∀ x∈Ioo (-R) R,h (-x)=h x) ∧
      (∀ x∈Ioo (-R) R,
        let p := deriv h x
        HasDerivAt h (c30rTod5RoundedSlopeOfSignedRadialCurrent (a x) (d x) (q x)) x ∧
        0<1-d x*p^2 ∧ a x*p/Real.sqrt (1-d x*p^2)=q x) ∧
      ∀ x∈Ioo (-R) R,∀ y∈Ioo (-R) R,∀ A M : ℝ,0<A →
        (∀ s∈uIcc x y,A≤a s ∧ |q s|≤M) →
        |h y-h x|≤(M/A)*|y-x| := by
  let O := Ioo (-R) R
  let p := fun x=>c30rTod5RoundedSlopeOfSignedRadialCurrent (a x) (d x) (q x)
  let h := fun x=>B+∫ y in ref..x,p y
  have Oop : IsOpen O := isOpen_Ioo
  have z0 : (0:ℝ)∈O := ⟨neg_lt_zero.mpr R₀,R₀⟩
  have ort (x : ℝ) (X : x∈O) : -x∈O := ⟨by linarith only [X.2],by linarith only [X.1]⟩
  obtain ⟨pS,H⟩ := c30rTod5_the_same_signed_model_current_uses_the_original_even_metric_to_keep_the_height_slope_odd
    O a d q aC dC qC a₀ d₀ ea ed eq
  have seg (x y : ℝ) (X : x∈O) (Y : y∈O) : uIcc x y⊆O := by
    intro z Z
    exact ⟨(lt_min X.1 Y.1).trans_le Z.1,Z.2.trans_lt (max_lt X.2 Y.2)⟩
  have In (x y : ℝ) (X : x∈O) (Y : y∈O) : IntervalIntegrable p volume x y :=
    (pS.continuousOn.mono (seg x y X Y)).intervalIntegrable
  have pMeas (x : ℝ) (X : x∈O) : StronglyMeasurableAtFilter p (𝓝 x) := by
    let v := (x-R)/2
    let w := (x+R)/2
    have vO : v∈O := ⟨by dsimp only [v]; linarith only [X.1],by dsimp only [v]; linarith only [R₀,X.2]⟩
    have wO : w∈O := ⟨by dsimp only [w]; linarith only [R₀,X.1],by dsimp only [w]; linarith only [X.2]⟩
    have vx : v<x := by dsimp only [v]; linarith only [X.1]
    have xw : x<w := by dsimp only [w]; linarith only [X.2]
    refine ⟨Ioc v w,mem_of_superset (Ioo_mem_nhds vx xw) (fun _ T=>⟨T.1,T.2.le⟩),?_⟩
    exact (In v w vO wO).1.aestronglyMeasurable
  have D (x : ℝ) (X : x∈O) : HasDerivAt h (p x) x :=
    (intervalIntegral.integral_hasDerivAt_right (In ref x refR X) (pMeas x X)
      (pS.continuousOn.continuousAt (Oop.mem_nhds X))).const_add B
  have hs : ContDiffOn ℝ ∞ h O :=
    (contDiffOn_infty_iff_deriv_of_isOpen Oop).2
      ⟨fun x X=>(D x X).differentiableAt.differentiableWithinAt,pS.congr (fun x X=>(D x X).deriv)⟩
  have diff (x y : ℝ) (X : x∈O) (Y : y∈O) :
      h y-h x=∫ t in x..y,p t := by
    have I := intervalIntegral.integral_add_adjacent_intervals (In ref x refR X) (In x y X Y)
    dsimp only [h]
    linarith only [I]
  refine ⟨h,hs,by simp only [h,intervalIntegral.integral_same,add_zero],?_,?_,?_⟩
  · intro x X
    have odm : (∫ t in (0:ℝ)..x,p (-t))= ∫ t in (0:ℝ)..x,-p t := by
      apply intervalIntegral.integral_congr
      intro t T
      exact (H t (seg 0 x z0 X T)).1
    rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_neg] at odm
    have J : (∫ t in (0:ℝ)..(-x),p t)=∫ t in (0:ℝ)..x,p t := by
      rw [intervalIntegral.integral_symm (-x) 0,odm,neg_neg]
    have E₁ := diff 0 (-x) z0 (ort x X)
    have E₂ := diff 0 x z0 X
    linarith only [J,E₁,E₂]
  · intro x X b
    have E : b=p x := (D x X).deriv
    rw [E]
    exact ⟨D x X,(H x X).2.1,(H x X).2.2.1⟩
  · intro x X y Y A M A₀ bd
    rw [diff x y X Y]
    have N := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=p) (a:=x) (b:=y) (C:=M/A) (fun s S=>by
        have T := uIoc_subset_uIcc S
        have U := seg x y X Y T
        rw [Real.norm_eq_abs]
        exact ((H s U).2.2.2.trans
          (div_le_div_of_nonneg_left (abs_nonneg _) A₀ (bd s T).1)).trans
            (div_le_div_of_nonneg_right (bd s T).2 A₀.le))
    simpa only [Real.norm_eq_abs] using N

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_signed_rounded_current_constructs_one_smooth_even_spacelike_height_with_its_original_rim_value