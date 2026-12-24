import integration_tod3.RecoveryActualSelectedRawAngularClockAndHarmonicOrbitRegistration
import integration_tod3.RecoveryActualOriginalRestHarmonicSpheresEventuallyAdmitProtectedSweep

/-! The spatial projection of the ACTUAL matching MP diffeomorphism,
not an independent chart, descends automatically to the physical orbit
space: its true differential sends alpha*T to the time axis. Its value
on H.selectedEnd.ι(x) reads its own written development at G(x), in
the actual harmonic chart of the original electrovac receipt. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic MPCenters ConverseGlue
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_recovery_matching_MP_full_affine_original_stationary_flow
    (H : ClassificationInput (M:=M) (S:=S)) {k : ℕ} (P : MPCenters k)
    (α θ : ℝ) (C : ChartDiffeo H.outside (MPregion P)) (matchC : MatchesMPInAt H P α θ C)
    (x : M) (hx : x∈H.outside) (t : ℝ) :
    C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0 := by
  let c : ℝ→M := fun s=>H.flow.eval s x
  let g := C.toFun ∘ c
  let v : SpaceTimeModel := α⁻¹ • eAxis 0
  let f : ℝ→SpaceTimeModel := fun s=>g s-s • v
  have ins (s : ℝ) : c s∈H.outside := (stationaryRestriction H.flow H.outside H.outside_stationary s ⟨x,hx⟩).property
  have d (s : ℝ) : HasDerivAt f 0 s := by
    let J := mfderiv STModel STModel C.toFun (c s)
    have dC : MDifferentiableAt STModel STModel C.toFun (c s) :=
      ((C.smooth _ (ins s)).contMDiffAt (H.actualOutside_isOpen.mem_nhds (ins s))).mdifferentiableAt (by simp)
    have dc : MDifferentiableAt RModel STModel c s := (H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
    have gd : DifferentiableAt ℝ g s := (dC.comp s dc).differentiableAt
    have j : fderiv ℝ g s 1=J (H.T (c s)) := by
      change fderiv ℝ (C.toFun∘c) s 1=_
      rw [←mfderiv_eq_fderiv,mfderiv_comp s dC dc]
      change J (velocity c s)=J (H.T (c s))
      rw [(H.complete_generator x).2 s]
    let w : SpaceTimeModel := J (H.T (c s))
    have wr : (α • w : SpaceTimeModel)=eAxis 0 := (J.map_smul α (H.T (c s))).symm.trans (matchC.2 (c s) (ins s)).1
    have v₁ : w=v := by
      unfold v
      rw [←wr,smul_smul,inv_mul_cancel₀ matchC.1.1.ne',one_smul]
    have g₁ := gd.hasFDerivAt.hasDerivAt
    change HasDerivAt g (fderiv ℝ g s 1) s at g₁
    have g₂ : HasDerivAt g v s := (j.trans v₁) ▸ g₁
    have k₁ : HasDerivAt (fun a:ℝ=>a • v) v s := by simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const v
    have H' := g₂.sub k₁
    change HasDerivAt f (v-v) s at H'
    rwa [sub_self] at H'
  have eq : f t=f 0 := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _=>(d s).differentiableAt.differentiableWithinAt) (fun s _=>(d s).deriv) (mem_univ t) (mem_univ 0)
  change g t-t • v=C.toFun (H.flow.eval 0 x)-(0:ℝ) • v at eq
  rw [H.flow.zero,zero_smul,sub_zero] at eq
  change g t=C.toFun x+(t/α) • eAxis 0
  calc
    _=(g t-t • v)+t • v := by abel
    _=C.toFun x+(t/α) • eAxis 0 := by rw [eq];simp only [v,smul_smul,div_eq_mul_inv]

theorem actual_recovery_matching_MP_spatial_map_constant_on_original_stationary_flow
    (H : ClassificationInput (M:=M) (S:=S)) {k : ℕ} (P : MPCenters k)
    (α θ : ℝ) (C : ChartDiffeo H.outside (MPregion P)) (matchC : MatchesMPInAt H P α θ C)
    (x : M) (hx : x∈H.outside) (t : ℝ) :
    actualSingleCoulombSpatialProjection (C.toFun (H.flow.eval t x))=actualSingleCoulombSpatialProjection (C.toFun x) := by
  rw [actual_recovery_matching_MP_full_affine_original_stationary_flow H P α θ C matchC x hx t,map_add,map_smul,
    (mp_actual_one_pole_spatial_projection_slots 0).1,smul_zero,add_zero]

def actualRecoveryMatchingMPSpatialDevelopment
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k : ℕ} {P : MPCenters k} (C : ChartDiffeo H.outside (MPregion P)) (q : OrbitSpace H.flow H.outside) : SpaceModel :=
  actualSingleCoulombSpatialProjection (C.toFun (D.product (0,q)).val)

theorem actual_recovery_actual_matching_MP_chart_reads_developed_orbit
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    {k : ℕ} (P : MPCenters k) (α θ : ℝ) (C : ChartDiffeo H.outside (MPregion P))
    (m : MatchesMPInAt H P α θ C) (x : H.actualOutsideOpen) :
    actualSingleCoulombSpatialProjection (C.toFun x.val)=actualRecoveryMatchingMPSpatialDevelopment H τ D C (H.actualOrbitProjection x) := by
  let z := D.product.symm x
  have e : D.product z=x := D.product.apply_symm_apply x
  have proj : H.actualOrbitProjection x=z.2 := by rw [←e];exact D.orbit z.1 z.2
  let v := (D.product (0,z.2)).val
  have f : x.val=H.flow.eval z.1 v := (congrArg (fun y:H.actualOutsideOpen=>y.val) e).symm.trans (D.flow z.1 z.2)
  rw [proj]
  change actualSingleCoulombSpatialProjection (C.toFun x.val)=actualSingleCoulombSpatialProjection (C.toFun v)
  rw [f]
  exact actual_recovery_matching_MP_spatial_map_constant_on_original_stationary_flow H P α θ C m v (D.product (0,z.2)).property z.1

theorem actual_recovery_actual_matching_MP_has_original_end_spatial_registration
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (p : NNReal) (p1 : p<1) (lip : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement D.u))
    {k : ℕ} (P : MPCenters k) (α θ : ℝ) (C : ChartDiffeo H.outside (MPregion P))
    (m : MatchesMPInAt H P α θ C) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ R≥D.productRadius,∃ e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∃ R₀:ℝ,∀ x:SpaceModel,R₀<‖x‖→
        actualSingleCoulombSpatialProjection (C.toFun (H.selectedEnd.ι x))=
          (actualRecoveryMatchingMPSpatialDevelopment H τ D C ∘ e.symm) (restMassActualHarmonicSpatialForwardFromRaw D.m D.u x) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨R,lb,e,tar,ef,inv,orbit⟩ := actual_recovery_true_original_selected_orbit_has_harmonic_address H τ D
  let b := ‖normOriginalRestHarmonicSpatialDisplacement D.u 0‖
  let a := 1-(p:ℝ)
  have a0 : 0<a := sub_pos.mpr (show (p:ℝ)<1 from p1)
  refine ⟨R,lb,e,tar,ef,inv,max H.R ((R+b)/a),?_⟩
  intro x hx
  let k : H.FarLabel := ⟨x,(le_max_left _ _).trans_lt hx⟩
  let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  have big : R+b<a*‖x‖ := by rw [mul_comm];exact (div_lt_iff₀ a0).mp ((le_max_right _ _).trans_lt hx)
  have low := actual_recovery_solved_harmonic_forward_coercive_on_original_radius D.m D.u p p1 lip x
  have far : R<‖G x‖ := by change a*‖x‖-b≤‖G x‖ at low;linarith only [low,big]
  obtain ⟨src,r⟩ := orbit k far
  change e (H.actualTailQuotient k)=G x at r
  have q : e.symm (G x)=H.actualTailQuotient k := by rw [←r,e.left_inv src]
  have left := actual_recovery_actual_matching_MP_chart_reads_developed_orbit H τ D P α θ C m (H.actualTailCut k).val
  rw [H.actualTailCut_val] at left
  change _=actualRecoveryMatchingMPSpatialDevelopment H τ D C (e.symm (G x))
  rw [q]
  exact left

#print axioms actual_recovery_matching_MP_full_affine_original_stationary_flow
#print axioms actual_recovery_matching_MP_spatial_map_constant_on_original_stationary_flow
#print axioms actual_recovery_actual_matching_MP_chart_reads_developed_orbit
#print axioms actual_recovery_actual_matching_MP_has_original_end_spatial_registration
end
end EMClassification.Tod3.Recovery