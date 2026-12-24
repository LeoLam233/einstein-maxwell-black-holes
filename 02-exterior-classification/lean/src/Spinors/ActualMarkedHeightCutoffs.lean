import integration_tod3.SpinActualMarkedScalarGradientCovariance
import integration_tod3.SpinActualPhysicalCutoffGradient

/-! The manuscript's scaled compact cutoff is constructed from
the actual cylindrical height. In any original written chart
the gradient is read from the same registered far coordinate. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

omit [Fintype I] in
theorem actual_smooth_physical_scalar_reads_native
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    {u : M→ℝ} (Hu : ContMDiff CutModel RModel ∞ u) :
    ActualC30RMarkedSpinLift.SmoothRealScalar A u := by
  intro p
  have H : ContMDiffOn CutModel RModel ∞ u (univ : Set M) := Hu.contMDiffOn
  exact contMDiffOn_iff_contDiffOn.mp (H.comp (inverse p) (fun _ _=>mem_univ _))

theorem ActualSpinEndHeightCover.actual_high_height_reads_one_end_germ
    (D : ActualSpinEndHeightCover M I) (x : M) (s : 2<D.height x) :
    ∃ i,x∈D.tail i ∧ 2<D.depth i x ∧ D.height=ᶠ[𝓝 x] D.depth i := by
  have V : x∈⋃ i,{p | p∈D.tail i ∧ 2<D.depth i p} := by
    by_contra E
    have q : x∈{p | D.height p≤2} := (D.height_actual_sublevel 2 le_rfl).symm ▸ E
    exact not_le_of_gt s q
  obtain ⟨i,xi,si⟩ := mem_iUnion.mp V
  refine ⟨i,xi,si,?_⟩
  have C := ((D.depthSmooth i x xi).contMDiffAt ((D.tailOpen i).mem_nhds xi)).continuousAt
  filter_upwards [(D.tailOpen i).eventually_mem xi,C.eventually (lt_mem_nhds si)] with y hy z
  rw [D.height_on_end i hy,actual_spin_depth_profile_far _ z.le]

theorem ActualSpinEndHeightCover.actual_height_gradient_read_on_same_far_end
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (B : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤B^2) (x : M) (far : 2<D.height x) :
    let g := F.nativeScalarGradient x (D.height ∘ (A.chart x).symm) (A.chart x x)
    dot g g≤B^2 := by
  obtain ⟨i,xi,si,E⟩ := D.actual_high_height_reads_one_end_germ x far
  obtain ⟨p,hp,b⟩ := native i x xi si
  let e := A.chart p
  let y := e x
  have ht : y∈e.target := e.map_source hp
  have T : Tendsto e.symm (𝓝 y) (𝓝 x) := by
    simpa only [y,e.left_inv hp] using (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)).tendsto
  have ED := (E.comp_tendsto T).fderiv_eq (𝕜:=ℝ)
  have G : F.nativeScalarGradient p (D.height ∘ e.symm) y=
      F.nativeScalarGradient p (D.depth i ∘ e.symm) y := by
    unfold ActualC30RMarkedSpinLift.nativeScalarGradient
    rw [ED]
  have H := F.actual_marked_scalar_gradient_square_reads_same_actual_chart D.height
    (actual_smooth_physical_scalar_reads_native inverse D.height_smooth) (A.memSource x) hp
  change dot (F.nativeScalarGradient x (D.height ∘ (A.chart x).symm) (A.chart x x))
    (F.nativeScalarGradient x (D.height ∘ (A.chart x).symm) (A.chart x x))=
      dot (F.nativeScalarGradient p (D.height ∘ e.symm) y)
        (F.nativeScalarGradient p (D.height ∘ e.symm) y) at H
  rw [G] at H
  exact H.le.trans b

omit [Fintype I] in
theorem actual_marked_gradient_square_smul (c : ℝ) (v : Tangent) :
    dot (c • v) (c • v)=c^2*dot v v := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem ActualSpinEndHeightCover.actual_c30r_cutoff_support_and_gradient
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (B K : ℝ) (H : ∀ t,|deriv Real.smoothTransition t|≤K)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤B^2) (T : ℝ) (T0 : 2<T) :
    let χ := actualSpinSmoothTailCutoff T ∘ D.height
    let W := {x : M | D.height x∈Icc T (2*T)}
    ActualC30RMarkedSpinLift.SmoothRealScalar A χ ∧ HasCompactSupport χ ∧
      (∀ x,0≤χ x ∧ χ x≤1) ∧ (∀ x,D.height x≤T→χ x=1) ∧
      (∀ x,2*T≤D.height x→χ x=0) ∧
      (∀ x∈W,dot (F.nativeScalarGradient x (χ ∘ (A.chart x).symm) (A.chart x x))
        (F.nativeScalarGradient x (χ ∘ (A.chart x).symm) (A.chart x x))≤(K*B/T)^2) ∧
      ∀ x∉W,F.nativeScalarGradient x (χ ∘ (A.chart x).symm) (A.chart x x)=0 := by
  intro χ W
  have T1 : 1≤T := by linarith only [T0]
  have Tp : 0<T := by linarith only [T0]
  obtain ⟨S,C,V,B₁,B₂⟩ := D.actual_cutoffs_with_original_support T T1
  have Hd := actual_smooth_physical_scalar_reads_native inverse D.height_smooth
  refine ⟨actual_smooth_physical_scalar_reads_native inverse S,C,V,B₁,B₂,?_,?_⟩
  · intro x hx
    let e := A.chart x
    let y := e x
    let c := actualSpinTailCutoffSlope T (D.height x)
    let u := F.nativeScalarGradient x (D.height ∘ e.symm) y
    have ht : y∈e.target := e.map_source (A.memSource x)
    have hd := (((Hd x) y ht).contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)
    have h0 : D.height (e.symm y)=D.height x := congrArg D.height (e.left_inv (A.memSource x))
    have cD : HasDerivAt (actualSpinSmoothTailCutoff T) c ((D.height ∘ e.symm) y) := by
      change HasDerivAt _ _ (D.height (e.symm y))
      rw [h0]
      exact actual_spin_tail_cutoff_slope T (D.height x)
    have E : F.nativeScalarGradient x (χ ∘ e.symm) y=c • u :=
      F.actual_marked_scalar_gradient_reads_chain x (D.height ∘ e.symm) (actualSpinSmoothTailCutoff T) y c hd cD
    have cost : |c|≤K/T := by
      unfold c actualSpinTailCutoffSlope
      rw [abs_div,abs_neg,abs_of_pos Tp]
      exact (div_le_div_iff_of_pos_right Tp).mpr (H _)
    have sq : c^2≤(K/T)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) cost 2
    have U := D.actual_height_gradient_read_on_same_far_end F inverse B native x (T0.trans_le hx.1)
    have P : 0≤dot u u := by
      unfold dot
      nlinarith only [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]
    rw [E,actual_marked_gradient_square_smul]
    exact ((mul_le_mul_of_nonneg_right sq P).trans
      (mul_le_mul_of_nonneg_left U (sq_nonneg _))).trans_eq (by ring)
  · intro x hx
    let e := A.chart x
    let y := e x
    have ht : y∈e.target := e.map_source (A.memSource x)
    have hd := (((Hd x) y ht).contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)
    have h0 : D.height (e.symm y)=D.height x := congrArg D.height (e.left_inv (A.memSource x))
    have off : D.height x<T ∨ 2*T<D.height x := by
      by_contra! X
      exact hx ⟨X.1,X.2⟩
    have dc : HasDerivAt (actualSpinSmoothTailCutoff T) 0 ((D.height ∘ e.symm) y) := by
      change HasDerivAt _ _ (D.height (e.symm y))
      rw [h0,←actual_spin_tail_cutoff_slope_has_exact_support T _ Tp off]
      exact actual_spin_tail_cutoff_slope T (D.height x)
    simpa only [zero_smul,χ,e,y,Function.comp_assoc] using F.actual_marked_scalar_gradient_reads_chain x (D.height ∘ e.symm)
      (actualSpinSmoothTailCutoff T) y 0 hd dc

#print axioms ActualSpinEndHeightCover.actual_high_height_reads_one_end_germ
#print axioms ActualSpinEndHeightCover.actual_height_gradient_read_on_same_far_end
#print axioms ActualSpinEndHeightCover.actual_c30r_cutoff_support_and_gradient
end
end EMClassification.Tod3.SpinEnd
