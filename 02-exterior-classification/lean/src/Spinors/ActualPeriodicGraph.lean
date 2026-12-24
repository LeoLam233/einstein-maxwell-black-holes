import integration_tod3.SpinActualPeriodCellPoincare
import TOD4_GRAPH_WEAK_COMPLETION_R2

/-! The actual periodic mean-zero (H¹) graph on the genuine one-cell
Lebesgue measure. The graph core remembers same-function first derivatives;
its norm inequality comes from the audited cube Poincaré proof. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

abbrev PeriodCellScalar (T : ℝ) := Lp ℝ 2 (actualCubePeriodMeasure T)
abbrev PeriodCellGradient (T : ℝ) := Lp CubeGrad 2 (actualCubePeriodMeasure T)
abbrev PeriodCellPair (T : ℝ) := StationaryGraphHilbertPair (PeriodCellScalar T) (PeriodCellGradient T)

def IsCubePeriodic (T : ℝ) (f : CubePoint→ℝ) : Prop :=
  ∀ i : Fin 3, ∀ x, f (x+T•cubeCoordinate i)=f x

def actualPeriodScalar (T : ℝ) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) : PeriodCellScalar T :=
  (actualCell_continuous_memLp T f hf.continuous).toLp f

def actualPeriodGradient (T : ℝ) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) :
    PeriodCellGradient T :=
  (actualCell_continuous_memLp T _ (writtenCubeGradient_continuous f hf)).toLp _

def actualPeriodPair (T : ℝ) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) : PeriodCellPair T :=
  WithLp.toLp 2 (actualPeriodScalar T f hf,actualPeriodGradient T f hf)

theorem writtenCubeGradient_add (f g : CubePoint→ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    writtenCubeGradient (f+g)=writtenCubeGradient f+writtenCubeGradient g := by
  funext x
  ext i
  simp only [writtenCubeGradient_apply]
  change fderiv ℝ (f+g) x (cubeCoordinate i)=
    fderiv ℝ f x (cubeCoordinate i)+fderiv ℝ g x (cubeCoordinate i)
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem writtenCubeGradient_smul (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    writtenCubeGradient (c•f)=c•writtenCubeGradient f := by
  funext x
  ext i
  simp only [writtenCubeGradient_apply]
  change fderiv ℝ (c•f) x (cubeCoordinate i)=c•fderiv ℝ f x (cubeCoordinate i)
  rw [fderiv_const_smul (hf.differentiable (by simp) x)]
  rfl

theorem writtenCubeGradient_zero : writtenCubeGradient (0 : CubePoint→ℝ)=0 := by
  funext x
  ext i
  change fderiv ℝ (fun _ : CubePoint=> (0:ℝ)) x (cubeCoordinate i)=0
  simp

theorem actualPeriodPair_add (T : ℝ) (f g : CubePoint→ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    actualPeriodPair T (f+g) (hf.add hg)=actualPeriodPair T f hf+actualPeriodPair T g hg := by
  rw [actualPeriodPair,actualPeriodPair,actualPeriodPair,←WithLp.toLp_add]
  congr 1
  apply Prod.ext
  · exact MemLp.toLp_add (actualCell_continuous_memLp T f hf.continuous)
      (actualCell_continuous_memLp T g hg.continuous)
  · change actualPeriodGradient T (f+g) (hf.add hg)=
      actualPeriodGradient T f hf+actualPeriodGradient T g hg
    unfold actualPeriodGradient
    rw [←MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (writtenCubeGradient_add f g hf hg)))

theorem actualPeriodPair_smul (T : ℝ) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    actualPeriodPair T (c•f) (contDiff_const.smul hf)=c•actualPeriodPair T f hf := by
  rw [actualPeriodPair,actualPeriodPair,←WithLp.toLp_smul]
  congr 1
  apply Prod.ext
  · exact MemLp.toLp_const_smul c (actualCell_continuous_memLp T f hf.continuous)
  · change actualPeriodGradient T (c•f) (contDiff_const.smul hf)=
      c•actualPeriodGradient T f hf
    unfold actualPeriodGradient
    rw [←MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (writtenCubeGradient_smul f hf c)))

theorem actualPeriodPair_zero (T : ℝ) :
    actualPeriodPair T (0 : CubePoint→ℝ) contDiff_const=0 := by
  have h₀ : actualPeriodScalar T (0 : CubePoint→ℝ) contDiff_const=0 :=
    MemLp.toLp_zero _
  have hg : actualPeriodGradient T (0 : CubePoint→ℝ) contDiff_const=0 := by
    unfold actualPeriodGradient
    have m : MemLp (0 : CubePoint→CubeGrad) 2 (actualCubePeriodMeasure T) := actualCell_continuous_memLp T _ continuous_const
    exact (MemLp.toLp_congr _ m (Eventually.of_forall
      (congrFun writtenCubeGradient_zero))).trans (MemLp.toLp_zero _)
  unfold actualPeriodPair
  rw [h₀,hg]
  rfl

def actualPeriodicSmoothCore (T : ℝ) : Submodule ℝ (PeriodCellPair T) where
  carrier := {w | ∃ (f : CubePoint→ℝ), ∃ (hf : ContDiff ℝ ∞ f),
    IsCubePeriodic T f ∧ (∫ x,f x ∂actualCubePeriodMeasure T)=0 ∧
      actualPeriodPair T f hf=w}
  zero_mem' := ⟨0,contDiff_const,fun _ _=>rfl,by simp,actualPeriodPair_zero T⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,hfP,hfM,rfl⟩ ⟨g,hg,hgP,hgM,rfl⟩
    let _ : IsFiniteMeasure (actualCubePeriodMeasure T) := actualCellMeasure_finite T
    have If := (actualCell_continuous_memLp T f hf.continuous).integrable (by norm_num)
    have Ig := (actualCell_continuous_memLp T g hg.continuous).integrable (by norm_num)
    exact ⟨f+g,hf.add hg,fun i x=>congrArg₂ (·+·) (hfP i x) (hgP i x),
      (integral_add If Ig).trans (by rw [hfM,hgM,add_zero]),actualPeriodPair_add T f g hf hg⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,hfP,hfM,rfl⟩
    have hI : (∫ x,(c•f) x ∂actualCubePeriodMeasure T)=0 := by
      change (∫ x,c•f x ∂actualCubePeriodMeasure T)=0
      rw [integral_smul,hfM,smul_zero]
    exact ⟨c•f,contDiff_const.smul hf,fun i x=>congrArg (c•·) (hfP i x),hI,
      actualPeriodPair_smul T f hf c⟩

abbrev ActualPeriodicH1 (T : ℝ) := StationaryGraphCompleted (actualPeriodicSmoothCore T)

theorem actualPeriodicSmoothCore_scalarRead (T : ℝ) (f : CubePoint→ℝ)
    (hf : ContDiff ℝ ∞ f) :
    stationaryGraphScalarRead (actualPeriodPair T f hf)=actualPeriodScalar T f hf := rfl

theorem actualPeriodicSmoothCore_gradientRead (T : ℝ) (f : CubePoint→ℝ)
    (hf : ContDiff ℝ ∞ f) :
    stationaryGraphGradientRead (actualPeriodPair T f hf)=actualPeriodGradient T f hf := rfl

theorem actualPeriodicH1_poincare (T : ℝ) (hT : 0<T) :
    let P := Real.sqrt (1+(3/2)*T^2)
    0<P ∧ ∀ w : ActualPeriodicH1 T,
      ‖w‖≤P*‖stationaryGraphCompleteGradient (actualPeriodicSmoothCore T) w‖ := by
  let c : ℝ := (3/2)*T^2
  have hc : 0≤c := by dsimp [c]; positivity
  let D := actualPeriodicSmoothCore T
  have wc : IsClosed {w : PeriodCellPair T |
      ‖stationaryGraphScalarRead w‖^2≤c*‖stationaryGraphGradientRead w‖^2} :=
    isClosed_le ((stationaryGraphScalarRead.continuous.norm).pow 2)
      (continuous_const.mul ((stationaryGraphGradientRead.continuous.norm).pow 2))
  have hsmall : (D : Set (PeriodCellPair T)) ⊆ {w | 
      ‖stationaryGraphScalarRead w‖^2≤c*‖stationaryGraphGradientRead w‖^2} := by
    intro w hw
    change (∃ (f : CubePoint→ℝ), ∃ (hf : ContDiff ℝ ∞ f),
      IsCubePeriodic T f ∧ (∫ x,f x ∂actualCubePeriodMeasure T)=0 ∧ actualPeriodPair T f hf=w) at hw
    obtain ⟨f,hf,_hfP,hfM,rfl⟩ := hw
    exact actual_periodCell_meanZero_Poincare_norm T hT f hf hfM
  have hP : 0<Real.sqrt (1+c) := Real.sqrt_pos.2 (by linarith)
  change 0<Real.sqrt (1+c) ∧ _
  refine ⟨hP,fun w=>?_⟩
  have hp := closure_minimal hsmall wc w.property
  change ‖stationaryGraphCompleteScalar D w‖^2≤c*‖stationaryGraphCompleteGradient D w‖^2 at hp
  have hSq := stationaryGraph_complete_norm D w
  have hR : 0≤Real.sqrt (1+c)*‖stationaryGraphCompleteGradient D w‖ :=
    mul_nonneg hP.le (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hR).mp
  rw [hSq,mul_pow,Real.sq_sqrt (by linarith : 0≤1+c)]
  linarith only [hp, show (1+c)*‖stationaryGraphCompleteGradient D w‖^2 =
    ‖stationaryGraphCompleteGradient D w‖^2+c*‖stationaryGraphCompleteGradient D w‖^2 by ring]

#print axioms actualPeriodicSmoothCore
#print axioms actualPeriodicH1_poincare
end
end EMClassification.Tod3.SpinWeak
