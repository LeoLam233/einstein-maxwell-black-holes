import C30RSeatEndsTheActualNormalizedAnnularMaterialWriterOfTheChargedEndIsExactlyItsOriginalScaledGaussianWriterInEveryGenuineReceivingChartAfterOneBoundedCorotatingPhaseR2
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3
import integration_tod3.RestActualNativeSpatialSectionPull

/-! Use one actual final graph, the fixed physical angle α and the same
charged writer. If v is its scaled time and y₀ its scaled radius, the
previous moving angle is Φ(α,-y₀ v). This is a small extra angular
motion, not a new lapse or a different physical Maxwell field. The
projection columns are the literal derivatives of this phase change. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "P" => (ℝ×(ℝ×Y))

/-- The actual charged phase vector is linear in its time, radius and
two written angles. -/
def originalChargedFixedAlphaPhaseLinear : P→L[ℝ]E :=
  let head := ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
  let tail := ContinuousLinearMap.snd ℝ ℝ (ℝ×Y)
  let radius := (ContinuousLinearMap.fst ℝ ℝ Y).comp tail
  let angle := (ContinuousLinearMap.snd ℝ ℝ Y).comp tail
  head.smulRight (eAxis 0) + radius.smulRight (eAxis 1) + chargedGaussianAngleInjection.comp angle

private theorem originalChargedFixedAlphaPhaseLinear_read (x : P) :
    originalChargedFixedAlphaPhaseLinear x=originalChargedNativePhaseVector x := rfl

private theorem end_alpha_opNorm_prod {X Z₁ Z₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (f : X→L[ℝ]Z₁) (g : X→L[ℝ]Z₂) : ‖f.prod g‖≤‖f‖+‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(f x,g x)‖≤(‖f‖+‖g‖)*‖x‖
  rw [Prod.norm_def,add_mul]
  exact max_le ((f.le_opNorm x).trans (le_add_of_nonneg_right (by positivity)))
    ((g.le_opNorm x).trans (le_add_of_nonneg_left (by positivity)))

private theorem end_alpha_fixed_phase_graph_norm
    (r : W→L[ℝ]ℝ) (a : W→L[ℝ]Y) (v : W→ℝ) (b : (ℝ×Y)→Y) (x : W)
    (dv : DifferentiableAt ℝ v x)
    (db : DifferentiableAt ℝ b (-(r x*v x),a x)) :
    let c : W→ℝ×Y := fun y=>(-(r y*v y),a y)
    let f : W→E := fun y=>originalChargedFixedAlphaPhaseLinear (v y,r y,b (c y))
    DifferentiableAt ℝ f x ∧
    ‖fderiv ℝ f x‖≤‖originalChargedFixedAlphaPhaseLinear‖*
      (‖fderiv ℝ v x‖+‖r‖+‖fderiv ℝ b (c x)‖*
        (|v x| *‖r‖+|r x| *‖fderiv ℝ v x‖+‖a‖)) := by
  intro c f
  let V := fderiv ℝ v x
  let B := fderiv ℝ b (c x)
  let w := -(r x • V+v x • r)
  have v' : HasFDerivAt v V x := dv.hasFDerivAt
  have b' : HasFDerivAt b B (c x) := db.hasFDerivAt
  have sc : HasFDerivAt (fun y=> -(r y*v y)) w x :=
    (r.hasFDerivAt.mul v').neg
  have cc : HasFDerivAt c (w.prod a) x := sc.prodMk a.hasFDerivAt
  have bc : HasFDerivAt (b ∘ c) (B.comp (w.prod a)) x := b'.comp x cc
  have tc : HasFDerivAt (fun y=>(v y,r y,b (c y))) (V.prod (r.prod (B.comp (w.prod a)))) x :=
    v'.prodMk (r.hasFDerivAt.prodMk bc)
  have fc : HasFDerivAt f (originalChargedFixedAlphaPhaseLinear.comp (V.prod (r.prod (B.comp (w.prod a))))) x :=
    originalChargedFixedAlphaPhaseLinear.hasFDerivAt.comp x tc
  refine ⟨fc.differentiableAt,?_⟩
  rw [fc.fderiv]
  have wB : ‖w‖≤|v x| *‖r‖+|r x| *‖V‖ := by
    change ‖-(r x • V+v x • r)‖≤_
    rw [norm_neg]
    refine (norm_add_le (r x • V) (v x • r)).trans_eq ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_comm _ _
  have Wb : ‖w.prod a‖≤|v x| *‖r‖+|r x| *‖V‖+‖a‖ :=
    (end_alpha_opNorm_prod w a).trans (add_le_add_left wB ‖a‖)
  have Q := ((B.opNorm_comp_le (w.prod a)).trans
    (mul_le_mul_of_nonneg_left Wb (norm_nonneg B)))
  have U := (end_alpha_opNorm_prod r (B.comp (w.prod a))).trans
    (add_le_add_right Q ‖r‖)
  have T := (end_alpha_opNorm_prod V (r.prod (B.comp (w.prod a)))).trans
    (add_le_add_right U ‖V‖)
  exact (originalChargedFixedAlphaPhaseLinear.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (T.trans_eq (by ring)) (norm_nonneg _))

variable {M C : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace C] [ChartedSpace Y C]

theorem the_fixed_final_graph_alpha_coordinates_give_the_actual_three_columns_of_its_same_dilated_original_Hodge_room
    (J : ℝ→ℝ×C→M) (Γ : C→ℝ) (Φ : C×ℝ→C) (ε : ℝ)
    (i j : C) (s : W→M) (η : W→C) (v : W→ℝ) (x : W)
    (grp : ∀a u w,Φ (a,u+w)=Φ (Φ (a,u),w)) (zero : ∀a,Φ (a,0)=a) :
    let r : W→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ Y).comp originalCylinderAxisCL.toContinuousLinearMap
    let a : W→L[ℝ]Y := (ContinuousLinearMap.snd ℝ ℝ Y).comp originalCylinderAxisCL.toContinuousLinearMap
    let B : (ℝ×Y)→Y := fun z=>(chartAt Y j) (Φ ((chartAt Y i).symm z.2,z.1))
    let c : W→ℝ×Y := fun y=>(-(r y*v y),a y)
    let f : W→E := fun y=>originalChargedFixedAlphaPhaseLinear (v y,r y,B (c y))
    let write := originalChargedScaledCorotatingEvent J j Γ Φ ε
    (∀ᶠ y in 𝓝 x,s y=write (originalChargedNativePhaseVector (v y,r y,(chartAt Y j) (η y))) ∧
       Φ (η y,r y*v y)=(chartAt Y i).symm (a y)) →
    DifferentiableAt ℝ v x → DifferentiableAt ℝ B (c x) →
    MDifferentiableAt NativeSpaceTimeModel STModel write (f x) →
    write (f x)=s x ∧ MDifferentiableAt NativeSpaceModel STModel s x ∧
    (∀k : Ix3,
      let V := (fderiv ℝ f x) (endUnitAxis k)
      (mfderiv NativeSpaceTimeModel STModel write (f x)) V =
        (mfderiv NativeSpaceModel STModel s x) (endUnitAxis k) ∧
      ‖V‖≤‖originalChargedFixedAlphaPhaseLinear‖*
        (‖fderiv ℝ v x‖+‖r‖+‖fderiv ℝ B (c x)‖*
          (|v x| *‖r‖+|r x| *‖fderiv ℝ v x‖+‖a‖))*‖endUnitAxis k‖) := by
  intro r a B c f write physical dv db dw
  have ef : s =ᶠ[𝓝 x] write ∘ f := by
    filter_upwards [physical] with y hh
    have angle : Φ ((chartAt Y i).symm (a y),-(r y*v y))=η y := by
      rw [←hh.2,←grp,add_neg_cancel,zero]
    change s y=write (originalChargedFixedAlphaPhaseLinear (v y,r y,(chartAt Y j) (Φ ((chartAt Y i).symm (a y),-(r y*v y)))))
    rw [originalChargedFixedAlphaPhaseLinear_read,angle]
    exact hh.1
  obtain ⟨df,bnd⟩ := end_alpha_fixed_phase_graph_norm r a v B x dv db
  have h := (dw.hasMFDerivAt.comp x df.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq ef
  refine ⟨ef.self_of_nhds.symm,h.mdifferentiableAt,fun k=>⟨?_,?_⟩⟩
  · exact (congrArg (fun L : W→L[ℝ]E=> L (endUnitAxis k)) h.mfderiv).symm
  · exact ((fderiv ℝ f x).le_opNorm (endUnitAxis k)).trans
      (mul_le_mul_of_nonneg_right bnd (norm_nonneg _))

#print axioms the_fixed_final_graph_alpha_coordinates_give_the_actual_three_columns_of_its_same_dilated_original_Hodge_room

end
end EMClassification.Tod3.C30RSeatFlux
