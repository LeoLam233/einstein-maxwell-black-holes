import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_TILTED_MAXIMAL_LIMIT_PAYS_ZERO_LAPSE_ALONG_ITS_ENTIRE_SHORT_ORIGINAL_ORBIT
import TOD4_GRAPH_ACTUAL_LAPSE_CLUSTER_FROM_HIGHER_TILTED_POINT

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.SpinClifford Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2900000 in
/-- Actual graphcompact bad-height step from the real same
smooth maximal tilted limit and its true approximants. Both the
zero lapse and the short orbit come from this maximal limit;
the subsequence is the one used to approximate its already
written graph. It is not necessary to assume a priori that
the short higher part of the orbit stays on the limiting graph. -/
theorem actualGraph_same_true_maximal_tilted_limit_and_its_own_exhaustion_subsequence_pay_the_higher_original_bad_height
    {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ→Y→ℝ) (ε : ℕ→ℝ) (ε₀ : ∀ k,0<ε k)
    (i : ℕ→ℕ) (ic : Tendsto i atTop atTop)
    (G : Cov2) (w : SpaceModel→ℝ) (n : SpaceModel→SpaceTimeModel)
    (T : SpaceTimeModel→SpaceTimeModel) (p : ℝ→SpaceTimeModel)
    (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (R e t t₀ t₁ B C : ℝ) (R₀ : 0<R) (e₀ : 0<e)
    (tL : t₀<t) (tR : t<t₁) (B₀ : 0≤B) (C₀ : 0≤C)
    (J : MapsTo (actualGraphTiltedRepackImmersion w) (ball (0:SpaceModel) R) U)
    (dim : Module.finrank ℝ SpaceTimeModel=4)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun y=>G y i k) U)
    (sym : ∀ y i k,G y i k=G y k i) (det : ∀ y∈U,(G y).det≠0)
    (ng : ∀ y∈U,∀ v,(∀ a,chartB G y a v=0)→v=0)
    (wc : ContDiffOn ℝ ∞ w (ball (0:SpaceModel) R))
    (nc : ContDiffOn ℝ ∞ n (ball (0:SpaceModel) R)) (tc : ContDiffOn ℝ ∞ T U)
    (TK : ∀ x∈ball (0:SpaceModel) R,normKillingNear G T (actualGraphTiltedRepackImmersion w x))
    (ortho : ∀ y∈ball (0:SpaceModel) R,∀ a,
      chartB G (actualGraphTiltedRepackImmersion w y) (n y)
        (fderiv ℝ (actualGraphTiltedRepackImmersion w) y a)=0)
    (unit : ∀ y∈ball (0:SpaceModel) R,
      chartB G (actualGraphTiltedRepackImmersion w y) (n y) (n y)= -1)
    (pos : ∀ x∈ball (0:SpaceModel) R,∀ a : Tangent,a≠0→
      0<spinPhysicalQuadratic (actualGraphImmersionNativeH G (actualGraphTiltedRepackImmersion w) x) a)
    (maximal : ∀ y∈ball (0:SpaceModel) R,
      actualGraphImmersionMaximalGauge G (actualGraphTiltedRepackImmersion w) n y=0)
    (q₀ : -graphWrittenPair G (actualGraphTiltedRepackImmersion w) n (T∘actualGraphTiltedRepackImmersion w) 0=0)
    (qP : ∀ x∈ball (0:SpaceModel) R,
      0≤ -graphWrittenPair G (actualGraphTiltedRepackImmersion w) n (T∘actualGraphTiltedRepackImmersion w) x)
    (P : actualAxisRepack (p 0)=(t,0)) (W : w 0=t)
    (wB : ∀ y∈ball (0:SpaceModel) R,‖fderiv ℝ w y‖≤B)
    (pD : ∀ s∈Icc (-e) e,HasDerivAt p (T (p s)) s)
    (vert : ∀ y∈ball (0:SpaceModel) R,
      chartB G (actualGraphTiltedRepackImmersion w y) (n y) (eAxis 0)≠0)
    (V : ∀ y∈ball (0:SpaceModel) R,∀ a∈Icc t₀ t₁,∀ b∈Icc t₀ t₁,
      ‖actualGraphTiltedRepackDirection T (a,y)-actualGraphTiltedRepackDirection T (b,y)‖≤C*|a-b|)
    (X : (ℝ×SpaceModel)→Y×ℝ) (x : Y) (h : ℝ)
    (clock : ∀ s∈Icc (-e) e,X (actualAxisRepack (p s))=(x,h+s))
    (wₐ : ℕ→SpaceModel→ℝ)
    (Xc : ∀ y∈ball (0:SpaceModel) R,ContinuousAt X (w y,y))
    (limit : ∀ y∈ball (0:SpaceModel) R,Tendsto (fun k=>wₐ k y) atTop (𝓝 (w y)))
    (same : ∀ y∈ball (0:SpaceModel) R,∀ᶠ k in atTop,
      (X (wₐ k y,y)).2=u (i k) ((X (wₐ k y,y)).1))
    (limitL : ∀ y∈ball (0:SpaceModel) R,Tendsto (fun k=>L (i k) ((X (wₐ k y,y)).1)) atTop
      (𝓝 (-graphWrittenPair G (actualGraphTiltedRepackImmersion w) n
        (T∘actualGraphTiltedRepackImmersion w) y))) :
    ∃ h'∈graphZeroLapseHeights u L ε x,h<h' := by
  obtain ⟨d,d₀,de,E⟩ :=
    actualGraph_same_true_maximal_tilted_patch_contains_original_orbit_with_zero_lapse_along_the_very_same_segment
      G w n T p U Uo R e t t₀ t₁ B C R₀ e₀ tL tR B₀ C₀ J dim g sym det ng wc nc tc TK
      ortho unit pos maximal q₀ qP P W wB pD vert V
  let s := d/2
  have sD : s∈Icc (-d) d := ⟨by dsimp [s]; linarith only [d₀],(half_lt_self d₀).le⟩
  have sE : s∈Icc (-e) e := ⟨by linarith only [sD.1,de],sD.2.trans de⟩
  let y := (actualAxisRepack (p s)).2
  obtain ⟨Y,py,qy⟩ := E s sD
  have ep : X (w y,y)=(x,h+s) := by
    have re : actualAxisRepack (p s)=(w y,y) :=
      (congrArg actualAxisRepack py).trans (actualAxisRepack.apply_symm_apply _)
    rw [←re]
    exact clock s sE
  have LL := limitL y Y
  change -graphWrittenPair G (actualGraphTiltedRepackImmersion w) n
    (T∘actualGraphTiltedRepackImmersion w) y=0 at qy
  rw [qy] at LL
  refine ⟨h+s,actualGraph_zero_lapse_cluster_reads_same_higher_tilted_root u L ε ε₀ i ic X y
    (fun k=>wₐ k y) (w y) (limit y Y) (Xc y Y) (same y Y) LL x h s ep,?_⟩
  dsimp [s]
  linarith only [d₀]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_true_maximal_tilted_limit_and_its_own_exhaustion_subsequence_pay_the_higher_original_bad_height
