import integration_tod3.SpinActualPairedHeightBoundaryLimit
import integration_tod3.SpinActualExhaustionBudget

/-! Original compact spin tests use the proper physical cylindrical
height. The whole positive bulk is shown integrable by these compact
tests, not assumed integrable to justify the exhaustion. This is
the analytic passage in C30R (spin-error), with the genuine current
difference already subtracted and the same weighted source. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SwitchedFlux SpinRigidity
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_physical_nonnegative_spin_bulk_after_exhaustion
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
    [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
    (D : ActualSpinEndHeightCover M I)
    (W : ActualWrittenSwitchedField A) (J K : RestActualSpatialDivergenceField A)
    (src : M→ℝ) (srcI : Integrable src A.volume)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (nonnegative : ∀ x,0≤actualPhysicalPairedBulk W J K src x)
    (endLimit : Tendsto
      (fun n=>∫ x,actualPhysicalPairedCutoffBoundary W J K (D.markedCutoff n) x ∂A.volume)
      atTop (𝓝 0)) :
    Integrable (actualPhysicalPairedBulk W J K src) A.volume ∧
      (∫ x,actualPhysicalPairedBulk W J K src x ∂A.volume)≤∫ x,|src x| ∂A.volume := by
  let F := actualPhysicalPairedBulk W J K src
  let T := actualC30RSpinCutoffScale
  let c := D.markedCutoff
  let U := fun n=>{x : M | D.height x≤T n}
  have T1 (n : ℕ) : 1≤T n := by
    have N : 0≤(n:ℝ) := Nat.cast_nonneg n
    unfold T actualC30RSpinCutoffScale
    linarith only [N]
  have cuts (n : ℕ) :
      ContMDiff CutModel RModel ∞ (c n) ∧ HasCompactSupport (c n) ∧
      (∀ x,0≤c n x ∧ c n x≤1) ∧ (∀ x∈U n,c n x=1) :=
    let H := D.actual_cutoffs_with_original_support (T n) (T1 n)
    ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩
  have srcC (n : ℕ) : Integrable (fun x=>c n x*src x) A.volume := by
    have N := (cuts n).1.continuous.measurable.aestronglyMeasurable.mul srcI.aestronglyMeasurable
    refine srcI.norm.mono' N (Eventually.of_forall (fun x=>?_))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((cuts n).2.2.1 x).1,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) ((cuts n).2.2.1 x).2
  have C (n : ℕ) := actual_physical_spin_minus_switch_compact_book W J K src (c n)
    (compatible _ (cuts n).1) (cuts n).2.1 (srcC n) compatible pos
  have Um (n : ℕ) : MeasurableSet (U n) :=
    (isClosed_le D.height_smooth.continuous continuous_const).measurableSet
  have Umono : Monotone U := by
    intro n m h x hx
    exact hx.trans (by
      change (n:ℝ)+3≤(m:ℝ)+3
      have H : (n:ℝ)≤(m:ℝ) := by exact_mod_cast h
      linarith only [H])
  have Uall : (⋃ n,U n)=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := (eventually_atTop.mp
      (actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop (D.height x)))
    exact mem_iUnion.mpr ⟨n,hn n le_rfl⟩
  have Fm : AEStronglyMeasurable F A.volume := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(C n).1.aestronglyMeasurable)
    refine Eventually.of_forall (fun x=>?_ )
    apply tendsto_const_nhds.congr'
    filter_upwards [actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop (D.height x)] with n hn
    rw [(cuts n).2.2.2 x hn,one_mul]
  let G := fun x=>|Fm.mk F x|
  have GM : Measurable G := continuous_abs.measurable.comp Fm.stronglyMeasurable_mk.measurable
  have GN (x : M) : 0≤G x := abs_nonneg _
  have FG : F=ᵐ[A.volume]G := Fm.ae_eq_mk.mono (fun x hx=>by
    change F x=|Fm.mk F x|
    rw [←hx,abs_of_nonneg (nonnegative x)])
  have IF (n : ℕ) : IntegrableOn F (U n) A.volume := by
    apply ((C n).1.mono_measure Measure.restrict_le_self).congr
    filter_upwards [ae_restrict_mem (Um n)] with x hx
    rw [(cuts n).2.2.2 x hx,one_mul]
  have AE (n : ℕ) : F=ᵐ[A.volume.restrict (U n)] G := ae_mono Measure.restrict_le_self FG
  have gi (n : ℕ) : IntegrableOn G (U n) A.volume := (IF n).congr (AE n)
  have es (n : ℕ) : (∫ x,c n x*src x ∂A.volume)≤∫ x,|src x| ∂A.volume := by
    apply integral_mono (srcC n) srcI.abs
    intro x
    exact (le_abs_self _).trans (by
      rw [abs_mul,abs_of_nonneg ((cuts n).2.2.1 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) ((cuts n).2.2.1 x).2)
  have bd (n : ℕ) : (∫ x in U n,G x ∂A.volume)≤
      (∫ x,|src x| ∂A.volume)+(∫ x,actualPhysicalPairedCutoffBoundary W J K (c n) x ∂A.volume) := by
    have P : (∫ x in U n,G x ∂A.volume)=∫ x in U n,F x ∂A.volume := integral_congr_ae (AE n).symm
    rw [P,←integral_indicator (Um n)]
    have Mx : (∫ x,(U n).indicator F x ∂A.volume)≤∫ x,c n x*F x ∂A.volume := by
      apply integral_mono ((integrable_indicator_iff (Um n)).mpr (IF n)) (C n).1
      intro x
      change (U n).indicator F x≤c n x*F x
      by_cases hx : x∈U n
      · rw [indicator_of_mem hx,(cuts n).2.2.2 x hx,one_mul]
      · rw [indicator_of_notMem hx]
        exact mul_nonneg ((cuts n).2.2.1 x).1 (nonnegative x)
    exact Mx.trans ((C n).2.le.trans (add_le_add (es n) le_rfl))
  obtain ⟨Gint,Gbd⟩ := actual_nonnegative_exhaustion_budget G GM GN U Um Umono Uall gi
    (∫ x,|src x| ∂A.volume) _ endLimit bd
  exact ⟨Gint.congr FG.symm,(integral_congr_ae FG).le.trans Gbd⟩

#print axioms actual_marked_physical_nonnegative_spin_bulk_after_exhaustion
end
end EMClassification.Tod3.SpinEnd