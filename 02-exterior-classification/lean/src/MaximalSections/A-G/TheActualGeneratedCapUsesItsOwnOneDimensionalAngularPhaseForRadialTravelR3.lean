import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Both signed pages and the actual join have the same radius-dependent
phase speed. At a degenerate end, the rounded coefficient radius multiplies
the original near-horizon twist; the radial differential is not rounded. -/
def c30rTod5TrueCapPhaseSpeed (K : C30RTod5OriginalCapType)
    (t ε g ang k : ℝ) (x : ℝ) : ℝ :=
  t*(match K with
      | .asymptoticallyFlat => 0
      | .nondegenerate => ang
      | .degenerate => ang+c30rTod5PhysicalSignedEndRadius ε (x/g)*k)

theorem c30rTod5_true_cap_phase_speed_is_smooth_and_unchanged_by_exchange_of_the_actual_copies
    (K : C30RTod5OriginalCapType) (t ε g ang k : ℝ) (ep : 0<ε) :
    let m := c30rTod5TrueCapPhaseSpeed K t ε g ang k
    ContDiff ℝ ∞ m ∧ ∀ x,m (-x)=m x := by
  intro m
  have B := c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε ep
  have D : ContDiff ℝ ∞ (fun x : ℝ=>x/g) := contDiff_id.div_const _
  have row := B.2.2.2.2.1.comp D
  cases K with
  | asymptoticallyFlat =>
    change ContDiff ℝ ∞ (fun _ : ℝ=>t*0) ∧ ∀ _ : ℝ,t*0=t*0
    exact ⟨contDiff_const,fun _=>rfl⟩
  | nondegenerate =>
    change ContDiff ℝ ∞ (fun _ : ℝ=>t*ang) ∧ ∀ _ : ℝ,t*ang=t*ang
    exact ⟨contDiff_const,fun _=>rfl⟩
  | degenerate =>
    constructor
    · change ContDiff ℝ ∞ (fun x : ℝ=>t*(ang+c30rTod5PhysicalSignedEndRadius ε (x/g)*k))
      exact contDiff_const.mul (contDiff_const.add (row.mul contDiff_const))
    · intro x
      change t*(ang+c30rTod5PhysicalSignedEndRadius ε (-x/g)*k)=
        t*(ang+c30rTod5PhysicalSignedEndRadius ε (x/g)*k)
      rw [neg_div,B.2.2.2.2.2.2]

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I}
  {S : Set ℝ}

/-- The actual tangent of the same original angular action cancels the
whole cap shift, with its true phase speed. At fixed signed radius the
velocity has square -a. The mixed physical pair with the exact radial
direction vanishes and both radial signs retain the same negative
margin for sufficiently small speed. All statements are in the very
model matrix generated at this point of the actual cap roster. -/
theorem C30RTod5OriginalAngularCapSeed.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions
    (P : C30RTod5OriginalAngularCapSeed R S)
    (j : T) (s : ℝ) (Hs : s∈S) (y : SpaceModel)
    (Y : y∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target)
    (Z : E) (ang k : ℝ)
    (Y₀ : P.Y j (s,(L.symm y).2)=ang • Z)
    (W₀ : P.W j (s,(L.symm y).2)=k • Z) :
    let B := P.producesIntrinsicCaps
    let i := R.label j
    let m := c30rTod5TrueCapPhaseSpeed (P.kind i) (P.timeUnits i) (P.scale i) (P.gapUnits i)
      ang k (L.symm y).1
    let U := actualAxisRepack.symm ((1:ℝ),L (0,(-m) • Z))
    let V (b : ℝ) := actualAxisRepack.symm ((1:ℝ),L (b,(-m) • Z))
    let D := actualAxisRepack.symm ((0:ℝ),L (1,(0:E)))
    let G := B.writtenModel j s y
    let a := B.timeWeight j (s,y)
    let r := B.radialWeight j (s,y)
    B.drift j (s,y)=m • Z ∧ actualFillingPair4 G U U= -a ∧
      actualFillingPair4 G U D=0 ∧ actualFillingPair4 G D U=0 ∧ actualFillingPair4 G D D=r ∧
      (∀ b : ℝ,actualFillingPair4 G (V b) (V b)= -a+r*b^2) ∧
      ∃ b>0,actualFillingPair4 G (V b) (V b)<0 ∧ actualFillingPair4 G (V (-b)) (V (-b))<0 := by
  intro B i m U V D G a r
  have z : B.drift j (s,y)=m • Z := by
    change P.timeUnits i • (match P.kind i with
      | .asymptoticallyFlat => (0:E)
      | .nondegenerate => P.Y j (s,(L.symm y).2)
      | .degenerate => P.Y j (s,(L.symm y).2)+
          (match P.kind i with
          | .asymptoticallyFlat => c30rTod5TrueOuterRadius (P.scale i)
              (3*P.scale i-|(L.symm y).1/P.gapUnits i|)
          | _ => c30rTod5PhysicalSignedEndRadius (P.scale i) ((L.symm y).1/P.gapUnits i)) •
            P.W j (s,(L.symm y).2))=_
    unfold m c30rTod5TrueCapPhaseSpeed
    cases hk : P.kind i with
    | asymptoticallyFlat => simp [hk]
    | nondegenerate => simp [hk,Y₀,smul_smul]
    | degenerate => simp [hk,Y₀,W₀,smul_smul,add_smul,mul_add]
  have uc : c30rTod5TrueSignedTubeColumns L U=((1:ℝ),0,(-m) • Z) := by
    unfold c30rTod5TrueSignedTubeColumns U
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have vc (b : ℝ) : c30rTod5TrueSignedTubeColumns L (V b)=((1:ℝ),b,(-m) • Z) := by
    unfold c30rTod5TrueSignedTubeColumns V
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have dc : c30rTod5TrueSignedTubeColumns L D=((0:ℝ),1,0) := by
    unfold c30rTod5TrueSignedTubeColumns D
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have null : (-m) • Z + (1:ℝ) • (m • Z)=0 := by
    rw [one_smul,neg_smul,neg_add_cancel]
  have read := (B.actualModelRead j s y Hs Y).2
  have LL (b : ℝ) : actualFillingPair4 G (V b) (V b)= -a+r*b^2 := by
    rw [read,vc,z]
    dsimp only [c30rTod5StationaryPhysicalCappedTube,Prod.fst,Prod.snd]
    simp only [null,map_zero,add_zero]
    change -(a*1*1)+r*b*b= -a+r*b^2
    ring
  refine ⟨z,?_,?_,?_,?_,LL,?_⟩
  · simpa only [V,U,zero_pow (show (2:ℕ)≠0 by decide),mul_zero,add_zero] using LL 0
  · rw [read,uc,dc,z]
    simp only [c30rTod5StationaryPhysicalCappedTube,Prod.fst,Prod.snd,null,map_zero,_root_.zero_apply,
      zero_smul,zero_add,mul_one,mul_zero,neg_zero,add_zero]
  · rw [read,uc,dc,z]
    simp only [c30rTod5StationaryPhysicalCappedTube,Prod.fst,Prod.snd,null,map_zero,_root_.zero_apply,
      zero_smul,zero_add,mul_one,zero_mul,mul_zero,neg_zero,add_zero]
  · rw [read,dc,z]
    simp only [c30rTod5StationaryPhysicalCappedTube,Prod.fst,Prod.snd,map_zero,_root_.zero_apply,
      zero_smul,zero_add,mul_one,zero_mul,mul_zero,neg_zero,add_zero]
    rfl
  · have ap : 0<a := (B.physical j (s,y) ⟨Hs,Y⟩).1
    have rp : 0<r := (B.physical j (s,y) ⟨Hs,Y⟩).2.1
    let b := Real.sqrt (a/(2*r))
    have bp : 0<b := Real.sqrt_pos.mpr (div_pos ap (mul_pos (by norm_num) rp))
    have e : r*b^2=a/2 := by
      rw [Real.sq_sqrt (div_nonneg ap.le (by positivity))]
      field_simp
    refine ⟨b,bp,?_,?_⟩
    · rw [LL,e]
      linarith only [ap]
    · rw [LL,neg_sq,e]
      linarith only [ap]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_true_cap_phase_speed_is_smooth_and_unchanged_by_exchange_of_the_actual_copies
#print axioms EMClassification.Tod4.C30RTod5OriginalAngularCapSeed.the_generated_model_pays_its_exact_corotating_clock_and_two_radial_directions
