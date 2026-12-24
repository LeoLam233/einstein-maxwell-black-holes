import TOD4_S1_ACTUAL_ORIGINAL_CUT_AUXILIARY_TIMELIKE_BOX_R2

/-! The local homeomorphism used for the original cut contributes a
true smooth inverse and its exact clock conormal. A derivative
of the defining function is not introduced as a separate choice. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

theorem actualS1_same_smooth_written_box_has_native_inverse_conormal
    (f : SpaceModel→SpaceTimeModel) (z : SpaceModel) (F : ContDiffAt ℝ ∞ f z)
    (J : SpaceModel→L[ℝ] SpaceTimeModel) (Df : HasFDerivAt f J z)
    (v : SpaceTimeModel) (Jinj : Injective J) (vX : v∉LinearMap.range J.toLinearMap) :
    ∃ e : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (0,z)∈e.source ∧ EqOn e (fun p=>p.1 • v+f p.2) e.source ∧
      ContDiffAt ℝ ∞ e.symm (f z) ∧
      fderiv ℝ ((fun u : ℝ×SpaceModel=>u.1)∘e.symm) (f z) v=1 ∧
      (∀ w,fderiv ℝ ((fun u : ℝ×SpaceModel=>u.1)∘e.symm) (f z) (J w)=0) ∧
      (∀ᶠ y in 𝓝 z,(0,y)∈e.source ∧ e (0,y)=f y) := by
  let P := fun p : ℝ×SpaceModel=>p.1 • v+f p.2
  let L₀ := (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let L₁ : ℝ→L[ℝ] SpaceTimeModel := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let L : (ℝ×SpaceModel)→L[ℝ] SpaceTimeModel :=
    L₁.comp (ContinuousLinearMap.fst ℝ ℝ SpaceModel)+J.comp L₀
  have dP : HasFDerivAt P L (0,z) := by
    have p₁ : HasFDerivAt (fun p : ℝ×SpaceModel=>p.1 • v)
        (L₁.comp (ContinuousLinearMap.fst ℝ ℝ SpaceModel)) (0,z) :=
      L₁.hasFDerivAt.comp (0,z) (ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt
    have p₂ : HasFDerivAt (fun p : ℝ×SpaceModel=>f p.2) (J.comp L₀) (0,z) :=
      Df.comp (0,z) L₀.hasFDerivAt
    exact p₁.add p₂
  have sP : ContDiffAt ℝ ∞ P (0,z) :=
    (contDiff_fst.smul contDiff_const).contDiffAt.add (F.comp (0,z) contDiff_snd.contDiffAt)
  have inj := actualS1_auxiliary_transverse_time_column_has_injective_same_cut_jet J v Jinj vX L
    (fun _=>rfl)
  have dim : Module.finrank ℝ (ℝ×SpaceModel)=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  have sur : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) dim).mp inj
  let D : (ℝ×SpaceModel)≃L[ℝ] SpaceTimeModel :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have dIso : HasFDerivAt P D.toContinuousLinearMap (0,z) := dP
  let e := sP.toOpenPartialHomeomorph P dIso (by decide)
  have E : ((0,z):ℝ×SpaceModel)∈e.source := sP.mem_toOpenPartialHomeomorph_source dIso (by decide)
  have P0 : P (0,z)=f z := by
    change (0:ℝ) • v+f z=f z
    rw [zero_smul,zero_add]
  have H : ContDiffAt ℝ ∞ e.symm (P (0,z)) := sP.to_localInverse dIso (by decide)
  let ℓ := (fun u : ℝ×SpaceModel=>u.1)∘e.symm
  have HL : DifferentiableAt ℝ ℓ (P (0,z)) :=
    ((contDiff_fst.contDiffAt.comp (P (0,z)) H)).differentiableAt (by simp)
  have DL : HasFDerivAt (ℓ∘P)
      ((fderiv ℝ ℓ (P (0,z))).comp L) (0,z) := HL.hasFDerivAt.comp (0,z) dP
  have Fst : (ℓ∘P)=ᶠ[𝓝 (0,z)] (fun u : ℝ×SpaceModel=>u.1) :=
    (e.open_source.eventually_mem E).mono (fun u U=>
      congrArg Prod.fst (e.left_inv U))
  have Fd := DL.unique ((ContinuousLinearMap.fst ℝ ℝ SpaceModel).hasFDerivAt.congr_of_eventuallyEq Fst)
  have native (t : ℝ) (w : SpaceModel) :
      fderiv ℝ ℓ (f z) (t • v+J w)=t := by
    have Q := congrArg (fun A : (ℝ×SpaceModel)→L[ℝ]ℝ=>A (t,w)) Fd
    change fderiv ℝ ℓ (P (0,z)) (t • v+J w)=t at Q
    rwa [P0] at Q
  have T : fderiv ℝ ℓ (f z) v=1 := by simpa only [one_smul,map_zero,add_zero] using native 1 0
  have S (w : SpaceModel) : fderiv ℝ ℓ (f z) (J w)=0 := by
    simpa only [zero_smul,zero_add] using native 0 w
  refine ⟨e,E,fun _ _=>rfl,P0 ▸ H,T,S,?_⟩
  have Z : ContinuousAt (fun y : SpaceModel=>((0:ℝ),y)) z :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  filter_upwards [Z.tendsto.eventually (e.open_source.eventually_mem E)] with y Y
  refine ⟨Y,?_⟩
  change (0:ℝ) • v+f y=f y
  rw [zero_smul,zero_add]


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_smooth_written_box_has_native_inverse_conormal