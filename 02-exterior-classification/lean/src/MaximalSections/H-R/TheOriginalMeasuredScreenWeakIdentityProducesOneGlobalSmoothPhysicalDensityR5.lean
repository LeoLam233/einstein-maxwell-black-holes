import C30RTod5TheActualEuclideanAngleWeakEquationMakesItsSamePhysicalDensitySmoothR3
import C30RTod5TheOriginalMeasuredAngularWeakTestHasItsLiteralStrongL2CoordinateReadAndPhysicalDensityR2
import C30RTod5AllNativeSmoothRepresentativesOfOneMeasuredAngularSolutionAssembleIntoItsOwnGlobalDensityR3

namespace EMClassification.Tod4
open Set Filter Function Topology MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal
open Tod3.Recovery
noncomputable section
set_option autoImplicit false

local notation "E₂" => LabelPlane
local notation "IE" => 𝓘(ℝ,LabelPlane)
local notation "IA" => 𝓘(ℝ,ℝ×ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem derivativeZeroBeyondTheActualTestSupport
    (p : E₂→ℝ) (x : E₂) (off : x∉tsupport p) :
    fderiv ℝ p x=0 := by
  have H : p=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [(isClosed_tsupport p).isOpen_compl.eventually_mem off] with y Y
    by_contra hf
    exact Y (subset_tsupport p (show y∈Function.support p from hf))
  exact (((hasFDerivAt_const (c:=(0 : ℝ)) x)).congr_of_eventuallyEq H).fderiv

private theorem angularWeakTestOperatorIsZeroBeyondItsOwnSupport
    (a : Fin 2→Fin 2→E₂→ℝ) (b : Fin 2→E₂→ℝ) (p : E₂→ℝ)
    (x : E₂) (off : x∉tsupport p) :
    c30rTod5EuclideanAngularWeakOperator a b p x=0 := by
  have h (i j : Fin 2) :
      c30rTod5EuclideanAngularDerivative i
        (fun y=>a i j y*c30rTod5EuclideanAngularDerivative j p y) x=0 := by
    have eq : (fun y=>a i j y*c30rTod5EuclideanAngularDerivative j p y)=ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [(isClosed_tsupport p).isOpen_compl.eventually_mem off] with y Y
      rw [c30rTod5EuclideanAngularDerivative,derivativeZeroBeyondTheActualTestSupport p y Y]
      simp
    change fderiv ℝ (fun y=>a i j y*c30rTod5EuclideanAngularDerivative j p y) x (knActualAngularAxis i)=0
    rw [(((hasFDerivAt_const (c:=(0:ℝ)) x)).congr_of_eventuallyEq eq).fderiv]
    rfl
  simp only [c30rTod5EuclideanAngularWeakOperator,h,Finset.sum_const_zero,zero_sub]
  simp [c30rTod5EuclideanAngularDerivative,derivativeZeroBeyondTheActualTestSupport _ _ off]

/-- A density is smoothed with respect to its original angular area measure.
There is no separate weak unknown in the angular writer. The localized
physical weak identity includes the adjoint test divided by the true area
density; the exact original area change restores the divergence form in
the genuine Euclidean label chart. -/
theorem c30rTod5_one_measured_density_with_its_native_weak_angular_tests_has_one_smooth_physical_representative
    {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    [ChartedSpace (ℝ×ℝ) C] [IsManifold IA ∞ C] [CompactSpace C]
    (B : ActualOriginalAngleMetricAtlas C) (μ : Measure C)
    (read : ∀ i,μ.restrict (B.chart i).source=(B.localMeasure i).restrict (B.chart i).source)
    (positive : ∀ i z,z∈(B.chart i).target→0<B.realDensity i z)
    (smoothChart : ∀ i,ContMDiffOn IA IE ∞ (B.chart i) (B.chart i).source)
    (u : C→ℝ) (uM : Measurable u) (u₂ : MemLp u 2 μ)
    (O : C→Opens E₂) (o₀ : ∀ i,B.chart i i∈O i) (oT : ∀ i,(O i : Set E₂)⊆(B.chart i).target)
    (a : C→Fin 2→Fin 2→E₂→ℝ) (b : C→Fin 2→E₂→ℝ)
    (A : ∀ p i j,ContDiff ℝ ∞ (a p i j)) (B₀ : ∀ p i,ContDiff ℝ ∞ (b p i))
    (sym : ∀ p y,y∈O p→∀ i j,a p i j y=a p j i y)
    (c : C→ℝ) (cp : ∀ p,0<c p) (c1 : ∀ p,c p≤1)
    (ell : ∀ p y,y∈O p→∀ v : Fin 2→ℝ,c p*(∑ i,v i^2)≤∑ i,∑ j,a p i j y*v i*v j)
    (weak : ∀ (i : C) (V : Opens E₂),(V : Set E₂)⊆O i→
      ∀ p : E₂→ℝ,ContDiff ℝ ∞ p→HasCompactSupport p→tsupport p⊆V→
        ∫ x in (B.chart i).source∩(B.chart i) ⁻¹' (V : Set E₂),
          u x*(c30rTod5EuclideanAngularWeakOperator (a i) (b i) p (B.chart i x)/
            B.realDensity i (B.chart i x)) ∂μ=0) :
    ∃ f : C→ℝ,ContMDiff IA IR ∞ f ∧ f=ᵐ[μ]u ∧
      (∀ i, ∃ V : Opens E₂,B.chart i i∈V ∧ (V : Set E₂)⊆O i ∧
        ∃ r : E₂→ℝ,ContDiffOn ℝ ∞ r V ∧
          EqOn f (r∘B.chart i) ((B.chart i).source∩(B.chart i) ⁻¹' (V : Set E₂))) ∧
      ((∀ᵐ x ∂μ,0≤u x)→∀ x,0≤f x) ∧ ((¬u=ᵐ[μ]fun _=>0)→∃x,f x≠0) := by
  classical
  have loc (i : C) : ∃ V : Opens E₂,B.chart i i∈V ∧ (V : Set E₂)⊆O i ∧
    ∃ r : E₂→ℝ,ContDiffOn ℝ ∞ r V ∧
      r∘B.chart i=ᵐ[μ.restrict ((B.chart i).source∩(B.chart i) ⁻¹' (V : Set E₂))] u := by
    let e := B.chart i
    let d := B.realDensity i
    obtain ⟨W,Wo,Wi,Wt,uw,identity⟩ :=
      c30rTod5_the_same_angular_L2_density_and_its_measured_tests_read_in_their_actual_original_coordinate_room
        B μ read i (positive i) u uM u₂
    let U : Opens E₂ := ⟨W∩(O i : Set E₂),Wo.inter (O i).isOpen⟩
    have UO : (U : Set E₂)⊆O i := inter_subset_right
    have UW : (U : Set E₂)⊆W := inter_subset_left
    have Ut : (U : Set E₂)⊆e.target := UW.trans Wt
    have inU : e i∈U := ⟨Wi,o₀ i⟩
    have loc2 : MemLp (u∘e.symm) 2 ((volume : Measure E₂).restrict U) :=
      uw.mono_measure (Measure.restrict_mono UW le_rfl)
    have weakU (p : E₂→ℝ) (ps : ContDiff ℝ ∞ p) (pc : HasCompactSupport p) (pu : tsupport p⊆U) :
        (∫ z,c30rTod5EuclideanAngularWeakOperator (a i) (b i) p z*(u∘e.symm) z)=0 := by
      let f := c30rTod5EuclideanAngularWeakOperator (a i) (b i) p
      have zero (z : E₂) (Z : z∉U) : f z=0 :=
        angularWeakTestOperatorIsZeroBeyondItsOwnSupport _ _ _ _ (fun Q=>Z (pu Q))
      have fs : Continuous f := by
        have s₁ (j : Fin 2) : ContDiff ℝ ∞ (c30rTod5EuclideanAngularDerivative j p) := by
          unfold c30rTod5EuclideanAngularDerivative
          exact (ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
        dsimp only [f,c30rTod5EuclideanAngularWeakOperator]
        apply Continuous.sub
        · apply continuous_finset_sum _ (fun j _=>continuous_finset_sum _ (fun k _=>?_))
          have sg := (A i j k).mul (s₁ k)
          exact ((sg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
        · apply continuous_finset_sum _ (fun j _=>?_ )
          exact ((s₁ j).mul (B₀ i j)).continuous
      let F : E₂→ℝ := (U : Set E₂).indicator (fun z=>f z/d z)
      have FM : Measurable F := by
        have c : ContinuousOn (fun z=>f z/d z) (U : Set E₂) :=
          fs.continuousOn.div ((B.densityContinuous i).mono Ut)
            (fun z Z=>(positive i z (Ut Z)).ne')
        have eq : F=(U : Set E₂).piecewise (fun z=>f z/d z) (fun _=>0) := by
          funext z
          by_cases t : z∈(U : Set E₂)
          · rw [piecewise_eq_of_mem _ _ _ t]
            exact indicator_of_mem t _
          · rw [piecewise_eq_of_notMem _ _ _ t]
            exact indicator_of_notMem t _
        rw [eq]
        exact c.measurable_piecewise continuousOn_const U.isOpen.measurableSet
      have eU : IsOpen (e.source∩e ⁻¹' (U : Set E₂)) :=
        e.continuousOn.isOpen_inter_preimage e.open_source U.isOpen
      have eW : IsOpen (e.source∩e ⁻¹' W) :=
        e.continuousOn.isOpen_inter_preimage e.open_source Wo
      have xU : e.source∩e ⁻¹' (U : Set E₂)⊆e.source∩e ⁻¹' W :=
        fun _ h=>⟨h.1,UW h.2⟩
      have source : (∫ x in e.source∩e ⁻¹' W,u x*F (e x) ∂μ)=0 := by
        rw [←integral_indicator eW.measurableSet]
        have E : (e.source∩e ⁻¹' W).indicator (fun x=>u x*F (e x))=
            (e.source∩e ⁻¹' (U : Set E₂)).indicator (fun x=>u x*(f (e x)/d (e x))) := by
          funext x
          by_cases h : x∈e.source∩e ⁻¹' (U : Set E₂)
          · rw [indicator_of_mem (xU h),indicator_of_mem h]
            have k : e x∈(U : Set E₂) := h.2
            rw [show F (e x)=f (e x)/d (e x) from indicator_of_mem k _]
          · rw [indicator_of_notMem h]
            by_cases k : x∈e.source∩e ⁻¹' W
            · rw [indicator_of_mem k]
              have n : e x∉(U : Set E₂) := fun n=>h ⟨k.1,n⟩
              simp only [F,indicator_of_notMem n,mul_zero]
            · exact indicator_of_notMem k _
        rw [E,integral_indicator eU.measurableSet]
        exact weak i U UO p ps pc pu
      have op (z : E₂) : W.indicator (fun z=>d z*(u (e.symm z)*F z)) z=f z*(u∘e.symm) z := by
        by_cases Z : z∈U
        · rw [indicator_of_mem (UW Z)]
          rw [show F z=f z/d z from indicator_of_mem Z _]
          change d z*(u (e.symm z)*(f z/d z))=f z*u (e.symm z)
          calc
            _ = (d z*(d z)⁻¹)*(f z*u (e.symm z)) := by rw [div_eq_mul_inv];ring
            _ = _ := by rw [mul_inv_cancel₀ (positive i z (Ut Z)).ne',one_mul]
        · rw [zero z Z,zero_mul]
          by_cases Q : z∈W
          · simp only [indicator_of_mem Q,F,indicator_of_notMem Z,mul_zero]
          · exact indicator_of_notMem Q _
      have eq := (identity F FM).symm.trans source
      rw [←integral_indicator Wo.measurableSet] at eq
      have he : W.indicator (fun z=>d z*(u (e.symm z)*F z))=
          (fun z=>f z*(u∘e.symm) z) := funext op
      change (∫ z:E₂,W.indicator (fun z=>d z*(u (e.symm z)*F z)) z)=0 at eq
      rw [he] at eq
      exact eq
    obtain ⟨V,x,VU,r,rs,re⟩ :=
      c30rTod5_the_same_euclidean_angular_weak_density_is_smooth_in_its_own_physical_label_chart
        U (e i) inU (a i) (b i) (A i) (B₀ i) (fun y Y=>sym i y (UO Y))
        (c i) (cp i) (c1 i) (fun y Y=>ell i y (UO Y)) (u∘e.symm) loc2 weakU
    let q : C→E₂ := nullAreaChartExtension e.symm (e i)
    let X := e.source∩e ⁻¹' (V : Set E₂)
    let w := fun z=>ENNReal.ofReal (d z)
    have vo : IsOpen X := e.continuousOn.isOpen_inter_preimage e.open_source V.isOpen
    have qM : Measurable q := nullAreaChartExtension_measurable e.symm (e i)
    have qe (x : C) (X : x∈e.source) : q x=e x := by
      exact piecewise_eq_of_mem e.source (fun z=>e z) (fun _=>e i) X
    have restrict : μ.restrict X=(μ.restrict e.source).restrict (q ⁻¹' (V : Set E₂)) := by
      rw [Measure.restrict_restrict (V.isOpen.measurableSet.preimage qM),inter_comm]
      congr 1
      ext y
      constructor
      · rintro ⟨s,t⟩; exact ⟨s,by simpa only [mem_preimage,qe _ s] using t⟩
      · rintro ⟨s,t⟩; exact ⟨s,by simpa only [mem_preimage,qe _ s] using t⟩
    have mapq : Measure.map q (μ.restrict X)=((volume : Measure E₂).restrict V).withDensity w := by
      have eq : Measure.map q (μ.restrict X)=(Measure.map q (μ.restrict e.source)).restrict V := by
        ext s sm
        rw [restrict,Measure.map_apply qM sm,Measure.restrict_apply (sm.preimage qM),
          Measure.restrict_apply sm,Measure.map_apply qM (sm.inter V.isOpen.measurableSet)]
        rfl
      rw [eq,c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density B μ read i,
        Measure.restrict_restrict V.isOpen.measurableSet,inter_eq_left.mpr (VU.trans Ut),
        restrict_withDensity V.isOpen.measurableSet]
    have eq : r=ᵐ[Measure.map q (μ.restrict X)] u∘e.symm := by
      rw [mapq]
      exact re.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    have same := ae_eq_comp (qM.aemeasurable : AEMeasurable q (μ.restrict X)) eq
    refine ⟨V,x,VU.trans UO,r,rs,?_⟩
    filter_upwards [same,ae_restrict_mem vo.measurableSet] with z Z h
    change r (q z)=u (e.symm (q z)) at Z
    rw [qe z h.1,e.left_inv h.1] at Z
    exact Z
  choose V v₀ vt r rs repr using loc
  let Y (i : C) := (B.chart i).source∩(B.chart i) ⁻¹' (V i : Set E₂)
  have Yo (i : C) : IsOpen (Y i) :=
    (B.chart i).continuousOn.isOpen_inter_preimage (B.chart i).open_source (V i).isOpen
  have s₀ (i : C) : i∈Y i := ⟨B.centered i,v₀ i⟩
  have reg (i : C) : ContMDiffOn IA IR ∞ (r i∘B.chart i) (Y i) :=
    (contMDiffOn_iff_contDiffOn.mpr (rs i)).comp ((smoothChart i).mono inter_subset_left) (fun _ h=>h.2)
  obtain ⟨f,fs,fu,identity,sign,nonzero⟩ :=
    c30rTod5_the_same_measured_angular_weak_solution_and_all_its_original_local_representatives_produce_one_global_smooth_density
      μ (c30rTod5_the_one_original_angular_measure_is_positive_on_every_true_open_room_of_its_actual_metric_atlas B μ read positive)
      u Y Yo s₀ (fun i=>r i∘B.chart i) reg repr
  exact ⟨f,fs,fu,fun i=>⟨V i,v₀ i,vt i,r i,rs i,identity i⟩,sign,nonzero⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_measured_density_with_its_native_weak_angular_tests_has_one_smooth_physical_representative
