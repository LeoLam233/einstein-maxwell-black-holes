import integration_tod3.SpinActualMarkedHeightCutoffs
import integration_tod3.SpinActualMarkedCutoffPrice

/-! The true scalar gradient length is a continuous function of
the physical point. Its central compact bound and far-end bound
therefore give one bound for the derivative of the original spin
weight. The displayed regularization density is the actual one. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinEnd
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def physicalScalarGradientLength (F : ActualC30RMarkedSpinLift A) (u : M→ℝ) (x : M) : ℝ :=
  Real.sqrt (dot (F.actualOwnScalarGradient u x) (F.actualOwnScalarGradient u x))

theorem actual_gradient_dot_nonnegative (v : Tangent) : 0≤dot v v := by
  unfold dot
  nlinarith only [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem actualSquaredScalarGradient_written_continuous
    (F : ActualC30RMarkedSpinLift A) (u : M→ℝ) (us : SmoothRealScalar A u) (p : M) :
    let v := F.nativeScalarGradient p (u ∘ (A.chart p).symm)
    ContinuousOn (fun y=>dot (v y) (v y)) (A.chart p).target := by
  intro v
  let u' := u ∘ (A.chart p).symm
  have U : ContDiffOn ℝ ∞ u' (A.chart p).target := us p
  have d := U.fderiv_of_isOpen (A.chart p).open_target (by simp : ∞+1≤∞)
  have C (a : Ix3) : ContinuousOn (fun y=>v y a) (A.chart p).target := by
    have T (i : Ix3) : ContinuousOn (fun y=>(fderiv ℝ u' y (endUnitAxis i))*(F.coframe p y)⁻¹ i a)
        (A.chart p).target :=
      ((d.clm_apply (g:=fun _=>endUnitAxis i) contDiffOn_const).mul (F.markedInverseFrame_smooth p i a)).continuousOn
    have E := continuousOn_finsetSum (Finset.univ : Finset Ix3) (fun i _=>T i)
    refine E.congr (fun y _=>?_ )
    simp only [v,nativeScalarGradient,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualMarkedFrameRow,u']
  unfold dot
  exact ((C 0).mul (C 0)).add ((C 1).mul (C 1)) |>.add ((C 2).mul (C 2))

theorem actualPhysicalScalarGradientLength_continuous
    (F : ActualC30RMarkedSpinLift A) (u : M→ℝ) (us : SmoothRealScalar A u) :
    Continuous (F.physicalScalarGradientLength u) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := A.chart p
  let v := F.nativeScalarGradient p (u ∘ e.symm)
  let d := fun y=>Real.sqrt (dot (v y) (v y))
  have C : ContinuousOn d e.target :=
    Real.continuous_sqrt.comp_continuousOn (F.actualSquaredScalarGradient_written_continuous u us p)
  have pp : p∈e.source := A.memSource p
  have PE : e p∈e.target := e.map_source pp
  have CE := (C (e p) PE).continuousAt (e.open_target.mem_nhds PE)
  have eC := (e.continuousOn p pp).continuousAt (e.open_source.mem_nhds pp)
  have V : (d ∘ e)=ᶠ[𝓝 p] F.physicalScalarGradientLength u :=
    (e.open_source.eventually_mem pp).mono (fun x hx=>by
      have E := F.actual_marked_scalar_gradient_square_reads_same_actual_chart u us hx (A.memSource x)
      exact congrArg Real.sqrt E)
  exact (CE.comp eC).congr V

end ActualC30RMarkedSpinLift

end
end EMClassification.Tod3.SpinClifford

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

def ActualSpinEndHeightCover.markedWeight (D : ActualSpinEndHeightCover M I) (x : M) : ℝ≥0 :=
  ⟨actualPhysicalSpinWeight (D.height x),(actual_physical_spinWeight_positive _ (D.height_nonnegative x)).le⟩

theorem ActualSpinEndHeightCover.markedWeight_positive (D : ActualSpinEndHeightCover M I) (x : M) :
    0<D.markedWeight x := actual_physical_spinWeight_positive _ (D.height_nonnegative x)

theorem ActualSpinEndHeightCover.markedWeight_continuous (D : ActualSpinEndHeightCover M I) :
    Continuous D.markedWeight := by
  have C : Continuous (fun x=>((1+D.height x)^2)⁻¹) :=
    ((continuous_const.add D.height_smooth.continuous).pow 2).inv₀ (fun x=>
      (sq_pos_of_pos (by linarith only [D.height_nonnegative x] : 0<1+D.height x)).ne')
  exact C.subtype_mk _

theorem ActualSpinEndHeightCover.markedWeight_written_smooth
    (D : ActualSpinEndHeightCover M I)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target) :
    ActualC30RMarkedSpinLift.SmoothRealScalar A (fun x=>(D.markedWeight x:ℝ)) := by
  intro p
  have H := actual_smooth_physical_scalar_reads_native inverse D.height_smooth
  have P : ContDiffOn ℝ ∞ (fun y=>(1+D.height ((A.chart p).symm y))^2) (A.chart p).target :=
    (contDiffOn_const.add (H p)).pow 2
  exact P.inv (fun y _=>(sq_pos_of_pos
    (by linarith only [D.height_nonnegative ((A.chart p).symm y)] : 0<1+D.height ((A.chart p).symm y))).ne')

theorem ActualSpinEndHeightCover.actual_global_height_gradient_length_bounded
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (B : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤B^2) :
    ∃ C≥0,∀ x,F.physicalScalarGradientLength D.height x≤C := by
  let K := {x | D.height x≤2}
  let s := F.physicalScalarGradientLength D.height
  have c : Continuous s := F.actualPhysicalScalarGradientLength_continuous D.height
    (actual_smooth_physical_scalar_reads_native inverse D.height_smooth)
  have Kc : IsCompact K := by
    change IsCompact {x | D.height x≤2}
    rw [D.height_actual_sublevel 2 le_rfl]
    exact D.core 2 le_rfl
  have large (x : M) (hx : x∉K) : s x≤|B| := by
    have h : 2<D.height x := lt_of_not_ge hx
    have P := D.actual_height_gradient_read_on_same_far_end F inverse B native x h
    exact (Real.sqrt_le_sqrt P).trans_eq (Real.sqrt_sq_eq_abs B)
  by_cases nef : K.Nonempty
  · obtain ⟨p,pK,pmax⟩ := Kc.exists_isMaxOn nef c.continuousOn
    refine ⟨max (s p) |B|,(abs_nonneg B).trans (le_max_right _ _),fun x=>?_⟩
    by_cases xK : x∈K
    · exact (pmax xK).trans (le_max_left _ _)
    · exact (large x xK).trans (le_max_right _ _)
  · exact ⟨|B|,abs_nonneg _,fun x=>large x (fun hx=>nef ⟨x,hx⟩)⟩

theorem ActualSpinEndHeightCover.actual_regularization_density_is_same_physical_gradient
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (x : M) :
    let weight := fun y=>(D.markedWeight y:ℝ)
    let gradient := F.actualOwnScalarGradient weight x
    weight x+dot gradient gradient/weight x=
      actualPhysicalSpinRegularizationDensity (D.height x) (F.physicalScalarGradientLength D.height x) := by
  intro weight gradient
  let e := A.chart x
  let y := e x
  let s := D.height x
  let v := F.actualOwnScalarGradient D.height x
  have yT : y∈e.target := e.map_source (A.memSource x)
  have H := actual_smooth_physical_scalar_reads_native inverse D.height_smooth
  have d := (((H x) y yT).contDiffAt (e.open_target.mem_nhds yT)).differentiableAt (by simp)
  have E : D.height (e.symm y)=s := congrArg D.height (e.left_inv (A.memSource x))
  have ex : HasDerivAt actualPhysicalSpinWeight (-2/(1+s)^3) ((D.height ∘ e.symm) y) := by
    change HasDerivAt _ _ (D.height (e.symm y))
    rw [E]
    exact actual_physical_spinWeight_derivative s (D.height_nonnegative x)
  have g : gradient=(-2/(1+s)^3) • v :=
    F.actual_marked_scalar_gradient_reads_chain x (D.height ∘ e.symm) actualPhysicalSpinWeight y _ d ex
  unfold actualPhysicalSpinRegularizationDensity actualPhysicalSpinWeightDerivativePrice
  change weight x+dot gradient gradient/weight x=
    weight x+((2*Real.sqrt (dot v v))/(1+s)^3)^2/weight x
  rw [g,actual_marked_gradient_square_smul]
  congr 2
  simp only [div_pow,mul_pow,Real.sq_sqrt (ActualC30RMarkedSpinLift.actual_gradient_dot_nonnegative v)]
  ring

#print axioms ActualSpinEndHeightCover.markedWeight_written_smooth
#print axioms ActualSpinEndHeightCover.actual_global_height_gradient_length_bounded
#print axioms ActualSpinEndHeightCover.actual_regularization_density_is_same_physical_gradient
end
end EMClassification.Tod3.SpinEnd
