import C30RTod5TheActualGeneratedCapUsesItsOwnOneDimensionalAngularPhaseForRadialTravelR3

namespace EMClassification.Tod4
open Set Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S₀ : Set ℝ}

/-- The rounded physical radius of the already generated cap, with its
literal signed distance and the original units of this shell. -/
def c30rTod5ActualRoundedRadiusOfExistingCap (P:C30RTod5OriginalAngularCapSeed R S₀)
    (j:T)(y:SpaceModel):ℝ:=
  let i:=R.label j
  let d:=(L.symm y).1/P.gapUnits i
  match P.kind i with
  | .asymptoticallyFlat=>c30rTod5TrueOuterRadius (P.scale i) (3*P.scale i-|d|)
  | _=>c30rTod5PhysicalSignedEndRadius (P.scale i) d

theorem c30rTod5_the_generated_cap_coefficients_are_read_in_its_already_written_original_units
    (P:C30RTod5OriginalAngularCapSeed R S₀)(j:T)(s:ℝ)(y:SpaceModel):
    let C:=P.producesIntrinsicCaps
    let i:=R.label j
    let x:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
    let z:=(s,(L.symm y).2)
    C.timeWeight j (s,y)=
      (P.timeUnits i)^2*(match P.kind i with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
        | .nondegenerate=>P.Γ j z*(P.κ i*x)^2
        | .degenerate=>P.Γ j z*x^2) ∧
    C.radialWeight j (s,y)=
      (match P.kind i with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s
        | .nondegenerate=>P.Γ j z
        | .degenerate=>P.Γ j z/x^2)/(P.gapUnits i)^2 ∧
    C.screen j (s,y)=
      (match P.kind i with
       | .asymptoticallyFlat=>c30rTod5TrueADMEndH s*x^2
       | _=>(1:ℝ)) • P.γ j z ∧
    C.drift j (s,y)=P.timeUnits i • (match P.kind i with
      | .asymptoticallyFlat=>0
      | .nondegenerate=>P.Y j z
      | .degenerate=>P.Y j z+x • P.W j z):=by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- This is a congruence of the actual installed metric, not an
asymptotic comparison. In the overlap where the rounded radius still
equals the physical radius the three computations give precisely the
Cartesian, Rindler, and rescaled cylindrical comparison frames.
The purely radial differential is unchanged during rounding. -/
theorem c30rTod5_the_same_generated_cap_has_the_exact_compensated_travel_gram_in_each_of_its_three_native_physical_frames
    (P:C30RTod5OriginalAngularCapSeed R S₀)(j:T)(H₁:(1:ℝ)∈S₀)(y:SpaceModel)
    (Y:y∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target)
    (rp:0<c30rTod5ActualRoundedRadiusOfExistingCap P j y):
    let C:=P.producesIntrinsicCaps
    let i:=R.label j
    let x:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
    let z:=((1:ℝ),(L.symm y).2)
    let h:=match P.kind i with
      | .asymptoticallyFlat=>(P.timeUnits i)⁻¹
      | _=>(P.timeUnits i*x)⁻¹
    let a:=match P.kind i with
      | .degenerate=>P.gapUnits i*x
      | _=>P.gapUnits i
    let b:=match P.kind i with
      | .asymptoticallyFlat=>x⁻¹
      | _=>(1:ℝ)
    let X(u:ℝ×ℝ×E):SpaceTimeModel:=actualAxisRepack.symm
      (h*u.1,L (a*u.2.1,b • u.2.2-(h*u.1) • C.drift j (1,y)))
    ∀u v:ℝ×ℝ×E,actualFillingPair4 (C.writtenModel j 1 y) (X u) (X v)=
      (match P.kind i with
       | .asymptoticallyFlat=> -u.1*v.1+u.2.1*v.2.1
       | .nondegenerate=> -(P.Γ j z*(P.κ i)^2)*u.1*v.1+P.Γ j z*u.2.1*v.2.1
       | .degenerate=> -(P.Γ j z)*u.1*v.1+P.Γ j z*u.2.1*v.2.1) + P.γ j z u.2.2 v.2.2 :=by
  intro C i x z h a b X u v
  have cols(w:ℝ×ℝ×E):c30rTod5TrueSignedTubeColumns L (X w)=
      (h*w.1,a*w.2.1,b • w.2.2-(h*w.1) • C.drift j (1,y)):=by
    unfold c30rTod5TrueSignedTubeColumns X
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have m:=(C.actualModelRead j 1 y H₁ Y).2
  rw [m,cols u,cols v]
  simp only [c30rTod5StationaryPhysicalCappedTube,sub_add_cancel]
  have fields:=c30rTod5_the_generated_cap_coefficients_are_read_in_its_already_written_original_units P j 1 y
  have tNe: P.timeUnits i≠0:=(P.timeUnitsPos i).ne'
  have rNe: P.gapUnits i≠0:=(P.gapUnitsPos i).ne'
  have xNe:x≠0:=rp.ne'
  rw [fields.1,fields.2.1,fields.2.2.1]
  change -(P.timeUnits i ^ 2 * (match P.kind i with
    | .asymptoticallyFlat=>c30rTod5TrueADMEndH 1/(c30rTod5TrueADMEndQ 1)^2
    | .nondegenerate=>P.Γ j z*(P.κ i*x)^2
    | .degenerate=>P.Γ j z*x^2)*(h*u.1)*(h*v.1))+
    ((match P.kind i with
     | .asymptoticallyFlat=>c30rTod5TrueADMEndH 1
     | .nondegenerate=>P.Γ j z
     | .degenerate=>P.Γ j z/x^2)/(P.gapUnits i)^2)*(a*u.2.1)*(a*v.2.1)+
    ((match P.kind i with
      | .asymptoticallyFlat=> c30rTod5TrueADMEndH 1*x^2
      | _=>(1:ℝ)) • P.γ j z) (b • u.2.2) (b • v.2.2)=_
  cases k:P.kind i <;>
    simp [h,a,b,k,c30rTod5TrueADMEndH,c30rTod5TrueADMEndQ,map_smul,_root_.smul_apply,smul_eq_mul] <;>
    field_simp [tNe,rNe,xNe] <;> ring
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_generated_cap_has_the_exact_compensated_travel_gram_in_each_of_its_three_native_physical_frames
