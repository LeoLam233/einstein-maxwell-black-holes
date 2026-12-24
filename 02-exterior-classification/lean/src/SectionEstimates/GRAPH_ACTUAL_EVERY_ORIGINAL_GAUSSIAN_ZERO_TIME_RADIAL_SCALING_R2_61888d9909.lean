import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_WORDS_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The actual scaled coefficient at physical v=0. At ε=0
this is the original doubly zero (time and radial) label.
Both true angular coordinates are left unchanged. -/
def actualNHReferenceRadialScaleCL (ε : ℝ) : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  (axisRead 1).smulRight (ε • eAxis 1)+(axisRead 2).smulRight (eAxis 2)+(axisRead 3).smulRight (eAxis 3)

def actualNHReferenceRadialScaleWeight (ε : ℝ) (i : Ix4) : ℝ :=
  (![0,ε,1,1] : Ix4→ℝ) i

theorem actualNH_physical_zero_time_reference_axes (ε : ℝ) (i : Ix4) :
    actualNHReferenceRadialScaleCL ε (eAxis i)=actualNHReferenceRadialScaleWeight ε i • eAxis i := by
  fin_cases i <;> simp [actualNHReferenceRadialScaleCL,actualNHReferenceRadialScaleWeight,axisRead,eAxis]

theorem actualNH_physical_zero_time_reference_scale_is_the_true_native_dilation_then_erase_its_time
    (ε : ℝ) (x : SpaceTimeModel) :
    actualNHReferenceRadialScaleCL ε x=gncActualGaussianEraseTime (actualNHDilation ε x) := by
  obtain ⟨u,r,a,b⟩ := actualNH_same_native_dilation_axis_reads ε x
  have R : axisRead 1 (actualNHDilation ε x)=ε*axisRead 1 x := r
  have A : axisRead 2 (actualNHDilation ε x)=axisRead 2 x := a
  have B : axisRead 3 (actualNHDilation ε x)=axisRead 3 x := b
  rw [gnc_actual_gaussian_erase_time_is_original_shift]
  ext i
  fin_cases i <;>
    simp [actualNHReferenceRadialScaleCL,axisRead,eAxis] at u R A B ⊢ <;>
    linarith only [u,R,A,B]

theorem actualNH_physical_zero_time_reference_scale_moves_along_the_same_radial_line
    (ε : ℝ) (x : SpaceTimeModel) :
    actualNHReferenceRadialScaleCL ε x=
      actualNHReferenceRadialScaleCL 0 x+(ε*axisRead 1 x) • eAxis 1 := by
  simp [actualNHReferenceRadialScaleCL,smul_smul]
  rw [mul_comm (axisRead 1 x) ε]
  abel

set_option maxHeartbeats 5600000 in
/-- Any genuine diagonal linear map gives its exact ordinary
physical derivative word with all old axis multipliers, also
when some multipliers are zero. In particular, this is the
actual reference scale at the true Gaussian sheet. -/
theorem actualNH_genuine_axis_linear_scaling_controls_all_same_ordinary_gaussian_words
    (L : SpaceTimeModel→L[ℝ]SpaceTimeModel) (w : Ix4→ℝ)
    (axes : ∀ i,L (eAxis i)=w i • eAxis i)
    (f : SpaceTimeModel→ℝ) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V) (D : MapsTo L V U)
    (F : ContDiffOn ℝ ∞ f U) (I : List Ix4) :
    EqOn (gncActualOrdinaryWord I (f ∘ L))
      (fun x=>(I.map w).prod*gncActualOrdinaryWord I f (L x)) V := by
  have S (J : List Ix4) : ContDiffOn ℝ ∞ (gncActualOrdinaryWord J f) U := by
    induction J with
    | nil => exact F
    | cons i J ih => exact gnc_actual_smooth_partial_on_open _ _ Uo ih i
  induction I with
  | nil =>
    intro x _
    simp [gncActualOrdinaryWord]
  | cons i I ih =>
    intro x X
    let u := gncActualOrdinaryWord I f
    let m := (I.map w).prod
    have du := ((S I).contDiffAt (Uo.mem_nhds (D X))).differentiableAt (by simp)
    have lc : HasFDerivAt L L x := L.hasFDerivAt
    have r := (du.hasFDerivAt.comp x lc).const_mul m
    have e : gncActualOrdinaryWord I (f ∘ L)=ᶠ[𝓝 x](fun y=>m*u (L y)) :=
      (Vo.eventually_mem X).mono (fun y Y=>ih Y)
    change fderiv ℝ (gncActualOrdinaryWord I (f ∘ L)) x (eAxis i)=
      (w i*m)*fderiv ℝ u (L x) (eAxis i)
    rw [e.fderiv_eq,show fderiv ℝ (fun y=>m*u (L y)) x=_ from r.fderiv,
      _root_.smul_apply,ContinuousLinearMap.comp_apply,axes i,map_smul,smul_eq_mul,smul_eq_mul]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualNH_physical_zero_time_reference_axes
#print axioms EMClassification.Tod4.actualNH_physical_zero_time_reference_scale_is_the_true_native_dilation_then_erase_its_time
#print axioms EMClassification.Tod4.actualNH_physical_zero_time_reference_scale_moves_along_the_same_radial_line
#print axioms EMClassification.Tod4.actualNH_genuine_axis_linear_scaling_controls_all_same_ordinary_gaussian_words
