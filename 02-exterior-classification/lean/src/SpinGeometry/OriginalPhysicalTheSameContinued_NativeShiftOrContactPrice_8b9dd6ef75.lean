import C30RSeatSpin.OriginalPhysicalTheSameSelectedPhysicalCofinalFillingGraphsYieldTheUncutHorizontalSectionFromTheirMeasuredOriginalRooms
import C30RSeatSpin.OriginalPhysicalTheSameRetainedPositiveGraphsCarryTheirActualUncutContactPriceWithoutASecondLapseAssumptionR2

/-! The physical Ernst parameter of a continued positive solution
is not a second native shift deformation of that solution. On the
same native sharp atlas the auxiliary shift is identically zero;
the graph and its actual PDE therefore enter the original cofinal
limit unmodified. Its continued contact gap supplies its physical
lapse price in the retained charts, rather than a second estimate. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- The two reads of the zero auxiliary shift have identical
written tensors (on the whole written chart), hence exactly the
same pressure and unprojected physical residual. -/
theorem c30rTod2_the_true_sharp_atlas_has_no_second_native_shift_at_any_auxiliary_parameter
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A) (s μ : ℝ) (u : B→ℝ) :
    let N := F.nativeSharp s
    N.metricAt μ=N.metricAt 0 ∧
      (N.pressureAdmissible μ u ↔ N.pressureAdmissible 0 u) ∧
      actualFillingCompactADMPhysicalResidual A N μ u=actualFillingCompactADMPhysicalResidual A N 0 u := by
  intro N
  have e (t : ℝ) (p : B) (z : SpaceTimeModel) : N.metricAt t p z=F.G s p (actualAxisRepack z).2 := by
    let y := (actualAxisRepack z).2
    calc
      _ = N.metricAt t p (actualFillingNativeADMRead p y) := by
        simp only [N,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
          ContinuousLinearEquiv.apply_symm_apply,y]
      _ = _ := F.nativeSharpReadsAllOriginalMetricSlots s t p y
  have eq : N.metricAt μ=N.metricAt 0 := funext (fun p=>funext (fun z=>(e μ p z).trans (e 0 p z).symm))
  refine ⟨eq,?_ ,?_⟩
  · unfold ActualFillingNativeADMAtlas.pressureAdmissible
    rw [eq]
  · unfold actualFillingCompactADMPhysicalResidual
    rw [eq]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The exact physical input from continued positive solutions to
the uncut zero-parameter limit. The true retained room supplies
only its own chart, comparison angles and heights. The original
contact price and the original finite graph equations are both
read from the given solved sequence, not assumed a second time. -/
theorem c30rTod2_the_same_actual_continued_positive_maximal_graphs_produce_the_uncut_horizontal_section_with_no_separate_original_lapse_assumption
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,C30RTod5ActualSameFillingSharpFamily (A n))
    (L : ∀ n,ℝ→Y n→ℝ) (e : ∀ n,OpenPartialHomeomorph (C30RBase H) (Y n))
    (q₀ : C30RBase H) (t : ℕ→ℝ) (tL : Tendsto t atTop (𝓝 0))
    (h : ∀ n,Y n→ᵇℝ) (sol : ∀ n,C30RTod5ActualNormalizedSharpZero (F n) (e n q₀) (t n) (h n))
    (C : ∀ n b,ContDiffOn ℝ ∞ (h n∘((A n).chart b).symm) ((A n).chart b).target)
    (raw : ∀ p,c30rOldKillingNormAtBase D p<1)
    (contact : ∀ p,∀ᶠ n in atTop,
      let b := e n p
      t n∈Icc (0:ℝ) 1 ∧ (A n).chart b b=c30rModelCenter H p ∧
      L n (t n) b=c30rSourceL D Q p (t n) (c30rBaseOrigin H p) ∧
      0≤c30rTod5NativeSharpContactGap (F n) (L n) (t n) (h n) b) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let u := fun n q=>h n (e n q)
    (∀ p : C30RBase H,
      let x := c30rModelCenter H p
      let w := fun n=>c30rNativeHeight H (u n) p
      let G := fun r=>c30rGSharpFromOriginal D Q p r
      ∃ (V : Set SpaceModel) (N : ℕ) (lo hi : ℝ),
      IsOpen V ∧ V⊆(extChartAt CutModel p).target ∧
      (∀ y∈V,∀ v : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1) ∧
      (∀ n≥N,∀ y∈V,w n y∈Icc lo hi) ∧
      (∀ n≥N,V⊆((A n).chart (e n p)).target) ∧
      (∀ n≥N,EqOn (w n) (h n∘((A n).chart (e n p)).symm) V) ∧
      (∀ n≥N,∀ a y,y∈V→G (t n) (actualAxisRepack.symm (a,y))=
        ((F n).nativeSharp (t n)).metricAt 0 (e n p) (actualAxisRepack.symm (a,y))) ∧
      Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t w 0 x V N)) →
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono d ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      ∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧
        c30rZeroMeasuredSectionAt D Q p (c30rNativeHeight H w p) ∧
        c30rZeroIntrinsicGeometryAt D Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro u rooms
  let N (n : ℕ) := (F n).nativeSharp (t n)
  have same (n : ℕ) := c30rTod2_the_true_sharp_atlas_has_no_second_native_shift_at_any_auxiliary_parameter
    (A n) (F n) (t n) (t n) (h n)
  have P (n : ℕ) : (N n).pressureAdmissible (t n) (h n) :=
    (same n).2.1.mpr (sol n).2.2.1
  have Z (n : ℕ) : actualFillingCompactADMPhysicalResidual (A n) (N n) (t n) (h n)=0 :=
    (same n).2.2.trans (sol n).2.2.2
  have pre (p : C30RBase H) : ∀ᶠ n in atTop,
      let R := c30rPhysicalReadout D Q (t n) (u n) p
      t n∈Icc (0:ℝ) 1∧0<R.2.1∧0<R.2.2∧c30rScaledPhysicalLapse (t n) R.2.1 R.2.2≤c30rLocalMassRead (t n) R.2.1 := by
    obtain ⟨V,r,lo,hi,Vo,_,_,_,_,height,field,⟨P₀⟩⟩ := rooms p
    have xV := P₀.sub P₀.xV
    filter_upwards [eventually_ge_atTop r,contact p] with n nR C₀
    obtain ⟨S,xc,l,c⟩ := C₀
    have g (a : ℝ) : (F n).G (t n) (e n p) (c30rModelCenter H p)=
        c30rGSharpFromOriginal D Q p (t n) (actualAxisRepack.symm (a,c30rModelCenter H p)) := by
      have met := (field n nR a (c30rModelCenter H p) xV).symm
      have h := (F n).nativeSharpReadsAllOriginalMetricSlots (t n) 0 (e n p) (c30rModelCenter H p)
      exact h.symm.trans (by simpa only [actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,
        ContinuousLinearEquiv.apply_symm_apply] using met)
    have price := c30rTod2_the_same_late_filled_contact_cap_is_the_actual_uncut_measured_lapse_to_mass_inequality
      D Q (A n) (F n) (L n) (t n) S (e n p) p (h n) (u n) (raw p) V Vo xV xc
      (height n nR) g l (sol n).2.2.1
    exact ⟨S,price.1,price.2.1,price.2.2.2.2.mpr c⟩
  refine c30rTod2_one_actual_cofinal_positive_filling_family_and_its_registered_comparison_rooms_pay_the_original_horizontal_section_with_its_sharp_contact_cap
    D Q Y A N h t tL u q₀ (Eventually.of_forall (fun n=>(sol n).2.1)) C P Z raw pre ?_
  intro p
  obtain ⟨V,r,lo,hi,Vo,VT,clos,height,room,read,field,price⟩ := rooms p
  refine ⟨(fun n=>e n p),V,r,lo,hi,Vo,VT,clos,height,room,read,?_,price⟩
  intro n nR a y Y
  rw [(same n).1]
  exact field n nR a y Y

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_true_sharp_atlas_has_no_second_native_shift_at_any_auxiliary_parameter
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_continued_positive_maximal_graphs_produce_the_uncut_horizontal_section_with_no_separate_original_lapse_assumption
