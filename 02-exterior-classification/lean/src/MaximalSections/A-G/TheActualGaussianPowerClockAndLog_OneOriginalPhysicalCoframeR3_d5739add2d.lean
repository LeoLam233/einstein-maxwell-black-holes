import C30RTod5TheSameDegeneratePowerClockColumnsAreOneTrueInvertibleNativePhysicalCoframeR3
import C30RTod5TheSamePhysicalEndBlockControlsItsActualRelativeClockApertureDirectlyFromItsSpatialMetricR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric WedgeEdge
open Tod3.StationaryPrimitive
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
local notation "E" => ℝ×(ℝ×ℝ)
local notation "N" => C30RTod5GaussianChartModel

/-- The original normalized Gaussian frame, with an adapted radial
column tangent to the same physical clock, pays both relative estimates
required for global temporal splicing. The metric is exactly the original
pullback in this coframe. Compact physical bounds on that single metric,
not an auxiliary density model, are the inputs. -/
theorem c30rTod5_the_same_physical_power_clock_and_log_depth_pay_the_original_scaled_matching_aperture_in_their_actual_gaussian_room
    (H:ClassificationInput (M:=M) (S:=S)) (I:SpaceTimeModel≃L[ℝ]N)
    (Y:SpaceTimeModel→M) (z:SpaceTimeModel) (a σ r c K:ℝ)
    (σ₂:σ^2=1) (rp:0<r) (r1:r≤1) (cp:0<c) (K₀:0≤K)
    (YS : ContMDiffAt STModel STModel ∞ Y z)
    (Jinj : Injective (mfderiv STModel STModel Y z)) (t ℓ:M→ℝ)
    (ts:MDifferentiableAt STModel RModel t (Y z))
    (ls:MDifferentiableAt STModel RModel ℓ (Y z)) :
    let J := mfderiv STModel STModel Y z
    let L₀ := c30rTod5GaussianNativeClockFrame a σ r
    let L : N→L[ℝ]SpaceTimeModel := J.comp L₀
    let B : N→L[ℝ]N→L[ℝ]ℝ := (H.g (Y z)).bilinearComp L L
    let dt : TVec (Y z)→L[ℝ]ℝ := mfderiv STModel RModel t (Y z)
    let dl : TVec (Y z)→L[ℝ]ℝ := mfderiv STModel RModel ℓ (Y z)
    ‖B‖≤K →
    (∀w:E,c*‖w‖^2≤B (0,w) (0,w)) →
    (∀w:N,dt (L w)=r⁻¹*w.1) →
    (∀w:N,dl (L w)= -w.2.1) →
    (∀v,FutureCausal H.g H.timeDirection (Y z) v→0<dt v) →
    ∃ W:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let U:= (1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
      let κ := (1+3*K/c)⁻¹/U
      let T := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W t) 0
      let R := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W ℓ) 0
      0<κ ∧ 0<U ∧ Metric.ball T (κ*‖T‖)⊆H.actualGraphOwnScaledTemporalCone (Y z) W ∧ ‖R‖≤U*‖T‖ := by
  intro J L₀ L B dt dl bound gap timeD logD future
  let P : N→SpaceTimeModel := fun w=>z+L₀ w
  let F : N→M := Y∘P
  have P₀ : P 0=z := by simp [P]
  have F₀ : F 0=Y z := congrArg Y P₀
  have PL : HasFDerivAt P L₀ 0 := L₀.hasFDerivAt.const_add z
  have pm : HasMFDerivAt 𝓘(ℝ,N) STModel P 0 L₀ := hasMFDerivAt_iff_hasFDerivAt.mpr PL
  have yr : MDifferentiableAt STModel STModel Y (P 0) := P₀.symm ▸ YS.mdifferentiableAt (by simp)
  let JF : SpaceTimeModel→SpaceTimeModel→L[ℝ]SpaceTimeModel := fun p=>mfderiv STModel STModel Y p
  have eqJ : JF (P 0)=J := congrArg JF P₀
  have ff : HasMFDerivAt 𝓘(ℝ,N) STModel F 0 L := by
    change HasMFDerivAt 𝓘(ℝ,N) STModel (Y∘P) 0 (J.comp L₀)
    rw [←eqJ]
    exact yr.hasMFDerivAt.comp 0 pm
  have biJ : Function.Bijective J :=
    ⟨Jinj,(LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp Jinj⟩
  have bi : Function.Bijective L := biJ.comp (c30rTod5_the_actual_gaussian_power_clock_shear_has_an_exact_full_native_inverse a σ r σ₂ rp)
  have cTime : MDifferentiableAt STModel RModel t (F 0):=F₀.symm ▸ ts
  have cLog : MDifferentiableAt STModel RModel ℓ (F 0):=F₀.symm ▸ ls
  have rt : fderiv ℝ (t∘F) 0=r⁻¹ • ContinuousLinearMap.fst ℝ ℝ E := by
    have eq := (cTime.hasMFDerivAt.comp 0 ff).mfderiv
    rw [mfderiv_eq_fderiv,F₀] at eq
    rw [eq]
    apply ContinuousLinearMap.ext
    intro w
    exact timeD (w:N)
  let radial : N→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have rl : fderiv ℝ (ℓ∘F) 0= -radial := by
    have eq := (cLog.hasMFDerivAt.comp 0 ff).mfderiv
    rw [mfderiv_eq_fderiv,F₀] at eq
    rw [eq]
    apply ContinuousLinearMap.ext
    intro w
    exact logD (w:N)
  have len : ‖fderiv ℝ (ℓ∘F) 0‖≤(1:ℝ)*r⁻¹ := by
    rw [rl,norm_neg,one_mul]
    have rn : ‖radial‖≤1 := by
      refine radial.opNorm_le_bound zero_le_one (fun w=>?_ )
      rw [one_mul]
      change ‖w.2.1‖≤‖w‖
      exact (le_max_left ‖w.2.1‖ ‖w.2.2‖).trans (le_max_right ‖w.1‖ ‖w.2‖)
    exact rn.trans ((one_le_inv₀ rp).2 r1)
  obtain ⟨W,wp,rp',cone,ratio⟩:=
    c30rTod5_the_actual_normalized_physical_end_frame_and_its_spatial_lower_bound_pay_the_clock_and_log_radius_prices
      H I F ff.mdifferentiableAt t ℓ cTime cLog r⁻¹ c K 1 (inv_pos.mpr rp) cp K₀ zero_lt_one B bound gap rt len
      (ff.mfderiv.symm ▸ bi)
      (fun u v=>by rw [ff.mfderiv,F₀];rfl)
      (fun v V=>by
        have vv:FutureCausal H.g H.timeDirection (Y z) (L v):=by rwa [ff.mfderiv,F₀] at V
        have tv : 0<dt (L (v:N)):=future _ vv
        have tp : 0<r⁻¹*(v:N).1 := (timeD (v:N)) ▸ tv
        exact pos_of_mul_pos_right tp (inv_nonneg.mpr rp.le))
  refine ⟨W,wp,?_,?_,?_⟩
  · simpa only [one_mul] using rp'
  · simpa only [F₀] using cone
  · simpa only [F₀,one_mul] using ratio

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_power_clock_and_log_depth_pay_the_original_scaled_matching_aperture_in_their_actual_gaussian_room