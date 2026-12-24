import integration_tod3.SpinActualOriginalHalfTestSubtraction
import integration_tod3.SpinActualOriginalHalfFoldedLedger
import integration_tod3.SpinActualGrowingRimPhysicalLimit
import integration_tod3.SpinActualCompactCollarPartition
import integration_tod3.RestActualLapseStrictGlobal

/-! The weak law already gives separate compact integrability of
the scalar and gradient pieces. Test once on an auxiliary plateau
equal to one on a neighborhood of the *given* test support, then
multiply by that test and subtract. No Maxwell extension and no
additional boundary trace are needed for this step. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M]
  [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M]
  [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]

theorem actual_spin_any_true_compact_weak_switched_law_already_supplies_its_separate_physical_test_gradient_integrability
    (d:M→ℝ) (j:M→SpaceModel) (W:ActualPhysicalCompactSwitchStokes (A:=A) d j)
    (compatible:∀φ:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (c:M→ℝ) (cs:restActualSpatialWrittenSmooth A c) (ck:HasCompactSupport c):
    Integrable (fun x=>c x*d x) A.volume ∧
    Integrable (actualDoubleSwitchedPairing (A:=A) j c) A.volume:=by
  classical
  obtain ⟨L,lC,hL⟩:=exists_compact_superset ck
  obtain ⟨b,bone,bzero,_⟩:=exists_contMDiffMap_one_nhds_of_subset_interior
    CutModel (n:=(⊤:ENat)) (isClosed_tsupport c) hL
  have bK:tsupport (b:M→ℝ)⊆L:=by
    apply closure_minimal _ lC.isClosed
    intro x hx
    by_contra bad
    exact hx (bzero x bad)
  have bk:HasCompactSupport (b:M→ℝ):=lC.of_isClosed_subset isClosed_closure bK
  have bs:restActualSpatialWrittenSmooth A b:=compatible b b.contMDiff
  let v:=actualPiecewiseSwitchedWeightedAt (A:=A) d j b
  have vi:Integrable v A.volume:=(W b bs bk).1
  have vd (x:M) (hx:x∈tsupport c):v x=d x:=by
    let e:=A.chart x
    let y:=e x
    have ys:y∈e.target:=e.map_source (A.memSource x)
    have tc:Tendsto e.symm (𝓝 y) (𝓝 x):=by
      have q:ContinuousAt e.symm y:=e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ys)
      simpa only [y,e.left_inv (A.memSource x)] using q.tendsto
    have h:(b:M→ℝ)=ᶠ[𝓝 x](fun _=>1):=bone.filter_mono (nhds_le_nhdsSet hx)
    have z:((b:M→ℝ) ∘ e.symm)=ᶠ[𝓝 y](fun _=>1):=h.comp_tendsto tc
    have df:fderiv ℝ ((b:M→ℝ) ∘ e.symm) y=0:=
      z.fderiv_eq.trans (hasFDerivAt_const (1:ℝ) y).fderiv
    change b x*d x+(fderiv ℝ ((b:M→ℝ) ∘ e.symm) y) (j x)=d x
    rw [h.self_of_nhds,df]
    change 1*d x+0=d x
    rw [add_zero,one_mul]
  have cc:=rest_mass_actual_written_lapse_continuous A c cs
  obtain ⟨G,hG⟩:=(ck.image cc.abs).bddAbove
  have cB (x:M):|c x|≤max G 0:=by
    by_cases hx:x∈tsupport c
    · exact (hG ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact le_max_right _ _
  have cv:Integrable (fun x=>c x*v x) A.volume:=by
    apply (vi.abs.const_mul (max G 0)).mono' (cc.aestronglyMeasurable.mul vi.aestronglyMeasurable)
    refine ae_of_all _ (fun x=>?_ )
    rw [Real.norm_eq_abs]
    change |c x*v x|≤max G 0*|v x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (cB x) (abs_nonneg _)
  have cd:Integrable (fun x=>c x*d x) A.volume:=cv.congr (ae_of_all _ (fun x=>by
    change c x*v x=c x*d x
    by_cases hx:x∈tsupport c
    · rw [vd x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]))
  refine ⟨cd,((W c cs ck).1.sub cd).congr (ae_of_all _ (fun x=>?_ ))⟩
  change c x*d x+actualDoubleSwitchedPairing (A:=A) j c x-c x*d x=_
  ring
variable {I:Type*} [Fintype I]

def ActualSpinEndHeightCover.actual_original_half_folded_book_assembled_from_the_native_weak_laws_true_limits_and_pointwise_physical_price
    (D:ActualSpinEndHeightCover M I) (W:Set M) (ρ:M→M) (J:ℕ→RestActualSpatialDivergenceField A) (src:ℕ→M→ℝ)
    (d:Bool→ℕ→M→ℝ) (j:Bool→ℕ→M→SpaceModel)
    (tested:∀k n,ActualPhysicalCompactSwitchStokes (A:=A) (d k n) (j k n))
    (compatible:∀φ:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ→ restActualSpatialWrittenSmooth A φ)
    (limits:∀k n i,Tendsto (actualDoubleCutoffSpinSwitchDifference (j k n) (J n) D.height) (D.markedEndFilter i) (𝓝 0))
    (nonnegative:∀k n x,x∈W→
      0≤actualDoubleSwitchedBulk (d k n) (J n) (src n) x+
        actualDoubleSwitchedBulk (d k n) (J n) (src n) (ρ x)):
    ActualOriginalHalfFoldedLedger D W ρ J src:=by
  refine ⟨d,j,tested,?_,?_,nonnegative⟩
  · intro k n m
    have h:1≤actualC30RSpinCutoffScale m:=by
      have nn:0≤(m:ℝ):=Nat.cast_nonneg m
      unfold actualC30RSpinCutoffScale
      linarith only [nn]
    obtain ⟨s,c,_⟩:=D.actual_cutoffs_with_original_support (actualC30RSpinCutoffScale m) h
    exact (actual_spin_any_true_compact_weak_switched_law_already_supplies_its_separate_physical_test_gradient_integrability
      (d k n) (j k n) (tested k n) compatible (D.markedCutoff m) (compatible _ s) c).2
  · intro k n i
    exact D.same_marked_end_limit_uniform i _ (limits k n i)


#print axioms actual_spin_any_true_compact_weak_switched_law_already_supplies_its_separate_physical_test_gradient_integrability
#print axioms ActualSpinEndHeightCover.actual_original_half_folded_book_assembled_from_the_native_weak_laws_true_limits_and_pointwise_physical_price
end
end EMClassification.Tod3.SpinEnd
