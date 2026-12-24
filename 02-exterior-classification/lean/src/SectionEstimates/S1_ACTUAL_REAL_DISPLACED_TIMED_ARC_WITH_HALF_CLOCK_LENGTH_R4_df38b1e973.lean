import TOD4_TOD5_S1_ACTUAL_FINITE_LIFTED_NATIVE_PATH_REGISTERS_ONE_PHYSICAL_WORD_WITH_ITS_CONTINUOUS_SOURCE_R5
import TOD4_S1_ACTUAL_TEMPORAL_TIMED_WORD_LENGTH_USES_PHYSICAL_SPEED_R3
import TOD4_S1_ACTUAL_TEMPORAL_EXP_DISPLACED_ORIGINAL_PHASE

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section

/-- Extend the displacement velocity by clamping its *argument* and
extend the position by integrating that velocity. Clamping position
itself would lose the correct endpoint derivative. This extension
keeps the original path and derivative on the whole closed time box. -/
theorem Tod4.actualS1_same_timed_piece_has_global_c1_read_with_original_closed_box_jets
    {U : Set GeodesicState} (T : ActualS1TemporalTimedPiece U) :
    ∃ x v : ℝ→SpaceTimeModel,Continuous x ∧ Continuous v ∧
      (∀ t,HasDerivAt x (v t) t) ∧ EqOn x T.x (Icc (0:ℝ) T.b) ∧ EqOn v T.v (Icc (0:ℝ) T.b) := by
  let J := Icc (0:ℝ) T.b
  let j := actualS1FiniteArcClockClamp T.b T.b0.le
  let w : J→SpaceTimeModel := fun t=>T.v t.val
  let v := w∘j
  have vc : Continuous v := (continuousOn_iff_continuous_domRestrict.mp T.vC).comp
    (actualS1_finite_arc_clock_clamp_lipschitz T.b T.b0.le).continuous
  let x := fun t => T.x 0 + ∫ s in (0:ℝ)..t,v s
  have E (t : ℝ) (tJ : t∈J) : v t=T.v t :=
    congrArg w (actualS1_finite_arc_clock_clamp_same_if_inside T.b T.b0.le t tJ)
  have d (t : ℝ) : HasDerivAt x (v t) t := by
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right (vc.intervalIntegrable 0 t)
      (vc.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp)) vc.continuousAt
  refine ⟨x,v,continuous_iff_continuousAt.mpr (fun t=>(d t).continuousAt),vc,d,?_,fun t tJ=>E t tJ⟩
  intro t tJ
  have part : uIcc (0:ℝ) t⊆J := by
    rw [uIcc_of_le tJ.1]
    exact fun _ S=>⟨S.1,S.2.trans tJ.2⟩
  have D (s : ℝ) (S : s∈uIcc (0:ℝ) t) : HasDerivAt T.x (v s) s := by
    rw [E s (part S)]
    exact T.jet s (part S)
  change T.x 0+(∫ s in (0:ℝ)..t,v s)=T.x t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D (vc.intervalIntegrable 0 t)]
  abel

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2100000 in
/-- Read a genuine displaced physical arc in its fixed source inverse
box. Reparametrize only its clock. Its tag in the separated temporal
path system is the actual auxiliary length, at least half its physical
clock. The two endpoints are exactly the selected inverse labels. -/
theorem ClassificationInput.actualS1_same_displaced_timed_arc_pays_a_true_lifted_path_of_at_least_half_clock
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ)
    (π : X→M) (W : Set X) (B : OpenPartialHomeomorph X M) (BW : B.source⊆W)
    (read : EqOn π B B.source) (p : M)
    (T : ActualS1TemporalTimedPiece (H.actualS1NativeOpenWiderPhysicalPhase V ε p B.target))
    (fast : ∀ t∈Icc (0:ℝ) T.b,(1/4:ℝ)<H.originalAuxiliaryNullMetric V p (T.x t) (T.v t) (T.v t))
    (KT : ∀ y∈B.target,H.g y (V y) (V y)<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y) :
    ∃ l, T.b/2≤l ∧
      ActualS1LiftedNativeWiderPath H V ε π W
        (B.symm ((extChartAt STModel p).symm (T.x 0)))
        (B.symm ((extChartAt STModel p).symm (T.x T.b))) l := by
  let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε p B.target
  let ρ : GeodesicState→ℝ := fun z=>Real.sqrt (H.originalAuxiliaryNullMetric V p z.1 z.2 z.2)
  obtain ⟨_,ρC⟩ := H.actualS1_true_native_wider_phase_is_open_with_same_length_density V VS ε p B.target
    B.open_target KT
  obtain ⟨x,v,xc,vc,d,ex,ev⟩ := actualS1_same_timed_piece_has_global_c1_read_with_original_closed_box_jets T
  have s (t : ℝ) (tJ : t∈Icc (0:ℝ) 1) : T.b*t∈Icc (0:ℝ) T.b :=
    ⟨mul_nonneg T.b0.le tJ.1,by simpa only [mul_one] using mul_le_mul_of_nonneg_left tJ.2 T.b0.le⟩
  have d' (t : ℝ) : HasDerivAt (fun t=>x (T.b*t)) (T.b • v (T.b*t)) t := by
    have y : HasDerivAt (fun s : ℝ=>T.b*s) T.b t :=
      by simpa only [mul_one] using (hasDerivAt_id' t).const_mul T.b
    exact (d (T.b*t)).scomp t y
  have phase (t : ℝ) (tJ : t∈Icc (0:ℝ) 1) : (x (T.b*t),T.b • v (T.b*t))∈Q := by
    rw [ex (s t tJ),ev (s t tJ)]
    have A := T.phase _ (s t tJ)
    change (T.x (T.b*t)∈(extChartAt STModel p).target) ∧
      (extChartAt STModel p).symm (T.x (T.b*t))∈B.target ∧ _ ∧ _ ∧ _
    refine ⟨A.1,A.2.1,?_,?_,?_⟩
    · rw [show H.originalAuxiliaryNullMetric V p (T.x (T.b*t)) (T.b • T.v (T.b*t)) (T.b • T.v (T.b*t))=
          T.b^2*H.originalAuxiliaryNullMetric V p (T.x (T.b*t)) (T.v (T.b*t)) (T.v (T.b*t)) by
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]; ring]
      exact mul_pos (sq_pos_of_pos T.b0) A.2.2.1
    · let G := actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (T.x (T.b*t)))
          (writtenTime V p (T.x (T.b*t))) ε
      let w := T.v (T.b*t)
      change G (T.b • w) (T.b • w)<0
      have N : G w w<0 := A.2.2.2.1
      rw [show G (T.b • w) (T.b • w)=T.b^2*G w w by
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]; ring]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos T.b0) N
    · let G := actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) (T.x (T.b*t)))
          (writtenTime V p (T.x (T.b*t))) ε
      let w := T.v (T.b*t)
      let W0 := writtenTime V p (T.x (T.b*t))
      change G (T.b • w) W0<0
      have N : G w W0<0 := A.2.2.2.2
      rw [show G (T.b • w) W0=T.b*G w W0 by simp only [map_smul,_root_.smul_apply,smul_eq_mul]]
      exact mul_neg_of_pos_of_neg T.b0 N
  have bc : Continuous (fun t : ℝ=>T.b*t) := continuous_const.mul continuous_id
  have cv : Continuous (fun t : ℝ=>T.b • v (T.b*t)) := (vc.comp bc).const_smul T.b
  let a : ActualS1TemporalWrittenPiece Q :=
    ⟨fun t=>x (T.b*t),fun t=>T.b • v (T.b*t),xc.comp bc,cv,fun t _=>d' t,phase⟩
  let A := actualS1NativePhysicalPieceOfWrittenOpenPhase H V ε p B.target a ρC
  let P : ActualS1LiftedNativeWiderPiece H V ε π W := ⟨B,BW,read,A⟩
  have L (t : ℝ) (tJ : t∈Icc (0:ℝ) 1) : T.b/2≤ρ (a.x t,a.v t) := by
    change T.b/2≤Real.sqrt (H.originalAuxiliaryNullMetric V p (x (T.b*t)) (T.b • v (T.b*t)) (T.b • v (T.b*t)))
    rw [ex (s t tJ),ev (s t tJ)]
    have h := fast _ (s t tJ)
    have s' : (1/2:ℝ)≤Real.sqrt (H.originalAuxiliaryNullMetric V p (T.x (T.b*t)) (T.v (T.b*t)) (T.v (T.b*t))) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [h])
    rw [show H.originalAuxiliaryNullMetric V p (T.x (T.b*t)) (T.b • T.v (T.b*t)) (T.b • T.v (T.b*t))=
          T.b^2*H.originalAuxiliaryNullMetric V p (T.x (T.b*t)) (T.v (T.b*t)) (T.v (T.b*t)) by
        simp only [map_smul,_root_.smul_apply,smul_eq_mul]; ring,
      Real.sqrt_mul (sq_nonneg T.b),Real.sqrt_sq T.b0.le,
      show T.b/2=T.b*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left s' T.b0.le
  have mc : ContinuousOn (fun t=>ρ (a.x t,a.v t)) (Icc (0:ℝ) 1) :=
    ρC.comp (a.xc.prodMk a.vc).continuousOn a.phase
  have LL : T.b/2≤P.length := by
    have I := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) (a:=(0:ℝ)) (b:=1)
      zero_le_one intervalIntegrable_const (mc.intervalIntegrable_of_Icc zero_le_one) L
    change T.b/2≤∫ t in (0:ℝ)..1,ρ (a.x t,a.v t)
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using I
  have E0 : P.event 0=B.symm ((extChartAt STModel p).symm (T.x 0)) := by
    change B.symm ((extChartAt STModel p).symm (x (T.b*0)))=_
    rw [mul_zero,ex (show (0:ℝ)∈Icc (0:ℝ) T.b from ⟨le_rfl,T.b0.le⟩)]
  have E1 : P.event 1=B.symm ((extChartAt STModel p).symm (T.x T.b)) := by
    change B.symm ((extChartAt STModel p).symm (x (T.b*1)))=_
    rw [mul_one,ex (show T.b∈Icc (0:ℝ) T.b from ⟨T.b0.le,le_rfl⟩)]
  have W0 := (P.actualS1_lifted_native_wider_piece_has_original_source_membership_and_read 0
    ⟨le_rfl,zero_le_one⟩).2.1
  have path : ActualS1LiftedNativeWiderPath H V ε π W (P.event 0) (P.event 1) (0+P.length) :=
    .append P (.constant W0)
  exact ⟨P.length,LL,by simpa only [zero_add,E0,E1] using path⟩

end
end EMClassification
#print axioms EMClassification.Tod4.actualS1_same_timed_piece_has_global_c1_read_with_original_closed_box_jets
#print axioms EMClassification.ClassificationInput.actualS1_same_displaced_timed_arc_pays_a_true_lifted_path_of_at_least_half_clock
