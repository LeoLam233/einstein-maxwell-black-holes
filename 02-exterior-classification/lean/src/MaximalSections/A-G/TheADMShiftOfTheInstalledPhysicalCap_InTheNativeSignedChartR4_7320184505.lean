import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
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

private theorem c30rTod5_outer_axis_reads_one_actual_matrix_column
    (M : Matrix Ix4 Ix4 ℝ) (i j : Ix4) :
    (M.mulVec (fun k=>eAxis j k)) i=M i j :=by
  unfold Matrix.mulVec dotProduct
  simp [eAxis,mul_ite]

/-- The installed cap's compensated angular leg is not another choice of
shift. It is the one read from the actual inverse four-by-four cap,
so the same vector is valid in the actual ADM interpolation law. -/
theorem c30rTod5_the_inverse_of_the_installed_cap_reads_its_own_exact_physical_angular_travel_phase
    (P:C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀)
    (j:T)(s:ℝ)(hs:s∈S₀)(y:SpaceModel)
    (Y:y∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target) :
    let G:=P.writtenModel j s y
    let Z:=P.drift j (s,y)
    let w:=actualAxisRepack.symm ((1:ℝ),L (0,-Z))
    (∀i:Ix3,actualFillingReadOriginalADMShift G i=(L (0,Z)) i) ∧
    w=WithLp.toLp 2 (Fin.cases (1:ℝ) (-actualFillingReadOriginalADMShift G)) ∧
    actualFillingPair4 G w w= -P.timeWeight j (s,y) :=by
  intro G Z w
  obtain ⟨⟨gd,_,_⟩,gclock⟩:C30RTod5WrittenTemporalTensor G:=(P.actualModelRead j s y hs Y).1
  have gu:IsUnit G.det:=isUnit_iff_ne_zero.mpr gd.ne
  have gs:((G⁻¹) 0 0)≠0:=gclock.ne
  let a:=P.timeWeight j (s,y)
  have col:c30rTod5TrueSignedTubeColumns L w=(1,0,-Z):=by
    unfold c30rTod5TrueSignedTubeColumns w
    rw [ContinuousLinearEquiv.apply_symm_apply,L.symm_apply_apply]
  have sq(v:SpaceTimeModel):actualFillingPair4 G w v=(-a)*v 0:=by
    have one:(c30rTod5TrueSignedTubeColumns L v).1=v 0:=rfl
    change actualFillingPair4 (P.writtenModel j s y) w v=(-a)*v 0
    rw [(P.actualModelRead j s y hs Y).2,col]
    have cancel : -Z+P.drift j (s,y)=0 := by change -Z+Z=0; exact neg_add_cancel Z
    simp only [c30rTod5StationaryPhysicalCappedTube,one_smul,cancel,map_zero,
      _root_.zero_apply,Prod.fst,Prod.snd,zero_mul,mul_zero,add_zero,one,a] <;> ring
  have coord(i:Ix4):actualFillingPair4 G w (eAxis i)=(G.mulVec (fun j=>w j)) i:=by
    unfold actualFillingPair4 Matrix.mulVec dotProduct
    simp [eAxis,ite_mul]
  have pr:G.mulVec (fun j=>w j)=(-a) • (fun j=>eAxis 0 j):=by
    funext i
    rw [←coord,sq]
    change (-a)*eAxis i 0=(-a)*eAxis 0 i
    congr 1
    by_cases h:i=0
    · subst i;rfl
    · simp [eAxis,h,Ne.symm h]
  have pr' (i:Ix4): w i=(-a)*(G⁻¹) i 0:=by
    have eq:=congrArg (fun u:Ix4→ℝ=>G⁻¹.mulVec u) pr
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ gu,Matrix.one_mulVec,Matrix.mulVec_smul] at eq
    exact (congrFun eq i).trans (congrArg (fun c:ℝ=>(-a)*c) (c30rTod5_outer_axis_reads_one_actual_matrix_column G⁻¹ i 0))
  have w₀:w 0=1:=rfl
  have sp(i:Ix3):w i.succ=(L (0,-Z)) i:=rfl
  have one:(-a)*(G⁻¹) 0 0=1:=(pr' 0).symm.trans w₀
  have W:L (0,-Z)=-(L (0,Z)):=by
    rw [←map_neg]
    exact congrArg (fun p:ℝ×E=>L p) (Prod.ext (neg_zero.symm) rfl)
  have sp'(i:Ix3):w i.succ=-(L (0,Z)) i:=by
    rw [sp,W]
    rfl
  have div(i:Ix3):w i.succ=(G⁻¹) i.succ 0/(G⁻¹) 0 0:=by
    apply (eq_div_iff gs).mpr
    rw [pr' i.succ]
    calc
      (-a)*(G⁻¹) i.succ 0*(G⁻¹) 0 0=((-a)*(G⁻¹) 0 0)*(G⁻¹) i.succ 0:=by ring
      _=_:=by rw [one,one_mul]
  have shift(i:Ix3):actualFillingReadOriginalADMShift G i=(L (0,Z)) i:=by
    change -(G⁻¹) i.succ 0/(G⁻¹) 0 0=_
    rw [neg_div,←div,sp',neg_neg]
  refine ⟨shift,?_,?_⟩
  · apply PiLp.ext
    intro i
    refine Fin.cases w₀ (fun j=>?_ ) i
    change w j.succ=-actualFillingReadOriginalADMShift G j
    rw [sp',shift]
  · rw [sq,w₀,mul_one]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_inverse_of_the_installed_cap_reads_its_own_exact_physical_angular_travel_phase
