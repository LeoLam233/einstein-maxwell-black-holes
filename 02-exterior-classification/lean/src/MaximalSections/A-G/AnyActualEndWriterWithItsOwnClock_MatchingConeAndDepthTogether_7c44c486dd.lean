import C30RTod5TheSamePhysicalEndBlockControlsItsActualRelativeClockApertureDirectlyFromItsSpatialMetricR3

namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "N" => ℝ×E

/-- Recenter the literal spacetime writer in the eventwise coframe of
its own clock and radial read. This is a norm comparison in the exact
physical cone, independent of the norm of the spacetime writer itself.
Nothing in the construction changes the measured spacetime metric. -/
theorem c30rTod5_the_actual_original_clock_adapted_columns_use_their_own_scaled_relative_price_after_centering_the_same_material_writer
    (H : ClassificationInput (M:=M) (S:=S)) (I : SpaceTimeModel≃L[ℝ]N)
    (Y : SpaceTimeModel→M) (z : SpaceTimeModel) (YS:MDifferentiableAt STModel STModel Y z)
    (Jinv : Bijective (mfderiv STModel STModel Y z))
    (L₀ : N≃L[ℝ]SpaceTimeModel) (t ell : M→ℝ)
    (ts : MDifferentiableAt STModel RModel t (Y z))
    (ls : MDifferentiableAt STModel RModel ell (Y z))
    (a d K C : ℝ) (ap : 0<a) (dp : 0<d) (K₀ : 0≤K) (Cp : 0<C) :
    let J : SpaceTimeModel→L[ℝ]SpaceTimeModel := mfderiv STModel STModel Y z
    let L : N→L[ℝ]SpaceTimeModel := J.comp L₀.toContinuousLinearMap
    let B := (H.g (Y z)).bilinearComp L L
    let dt : TVec (Y z)→L[ℝ]ℝ := mfderiv STModel RModel t (Y z)
    let dl : TVec (Y z)→L[ℝ]ℝ := mfderiv STModel RModel ell (Y z)
    ‖B‖≤K →
    (∀ v:E,d*‖v‖^2≤B (0,v) (0,v)) →
    (∀ v:N,dt (L v)=a*v.1) →
    ‖dl.comp L‖≤C*a →
    (∀ v,FutureCausal H.g H.timeDirection (Y z) v→0<dt v) →
    ∃ W : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      let U := (1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
      let b := (1+3*K/d)⁻¹/U
      let r := C*U
      let T := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W t) 0
      let R := fderiv ℝ (actualGraphWriteOwnEndClock (Y z) W ell) 0
      0<b ∧ 0<r ∧ Metric.ball T (b*‖T‖)⊆H.actualGraphOwnScaledTemporalCone (Y z) W ∧ ‖R‖≤r*‖T‖ := by
  intro J L B dt dl bnd gap readT readR future
  let P : N→SpaceTimeModel := fun w=>z+L₀ w
  let F : N→M := Y∘P
  have P₀ : P 0=z := by simp [P]
  have F₀ : F 0=Y z := congrArg Y P₀
  have PL : HasFDerivAt P L₀.toContinuousLinearMap 0 := L₀.toContinuousLinearMap.hasFDerivAt.const_add z
  have pm : HasMFDerivAt 𝓘(ℝ,N) STModel P 0 L₀.toContinuousLinearMap := hasMFDerivAt_iff_hasFDerivAt.mpr PL
  have yr : MDifferentiableAt STModel STModel Y (P 0) := P₀.symm ▸ YS
  let JF : SpaceTimeModel→SpaceTimeModel→L[ℝ]SpaceTimeModel := fun q=>mfderiv STModel STModel Y q
  have Jq : JF (P 0)=J := congrArg JF P₀
  have ff : HasMFDerivAt 𝓘(ℝ,N) STModel F 0 L := by
    change HasMFDerivAt 𝓘(ℝ,N) STModel (Y∘P) 0 (J.comp L₀.toContinuousLinearMap)
    rw [←Jq]
    exact yr.hasMFDerivAt.comp 0 pm
  have bi : Function.Bijective L := Jinv.comp L₀.bijective
  have cTime : MDifferentiableAt STModel RModel t (F 0) := F₀.symm ▸ ts
  have cLog : MDifferentiableAt STModel RModel ell (F 0) := F₀.symm ▸ ls
  have rf : fderiv ℝ (t∘F) 0=a • ContinuousLinearMap.fst ℝ ℝ E := by
    have eq := (cTime.hasMFDerivAt.comp 0 ff).mfderiv
    rw [mfderiv_eq_fderiv,F₀] at eq
    rw [eq]
    apply ContinuousLinearMap.ext
    intro w
    exact readT (w:N)
  have rd : fderiv ℝ (ell∘F) 0=dl.comp L := by
    have eq := (cLog.hasMFDerivAt.comp 0 ff).mfderiv
    rw [mfderiv_eq_fderiv,F₀] at eq
    exact eq
  have ln : ‖fderiv ℝ (ell∘F) 0‖≤C*a := rd.symm ▸ readR
  obtain ⟨W,m,r,cone,ratio⟩ :=
    c30rTod5_the_actual_normalized_physical_end_frame_and_its_spatial_lower_bound_pay_the_clock_and_log_radius_prices
      H I F ff.mdifferentiableAt t ell cTime cLog a d K C ap dp K₀ Cp B bnd gap rf ln
      (ff.mfderiv.symm ▸ bi) (fun u v=>by rw [ff.mfderiv,F₀];rfl)
      (fun v V=>by
        have vv:FutureCausal H.g H.timeDirection (Y z) (L v) := by rwa [ff.mfderiv,F₀] at V
        have tv : 0<dt (L (v:N)) := future _ vv
        have tp : 0<a*(v:N).1 := (readT (v:N)) ▸ tv
        exact pos_of_mul_pos_right tp ap.le)
  exact ⟨W,m,r,by simpa only [F₀] using cone,by simpa only [F₀] using ratio⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_clock_adapted_columns_use_their_own_scaled_relative_price_after_centering_the_same_material_writer
