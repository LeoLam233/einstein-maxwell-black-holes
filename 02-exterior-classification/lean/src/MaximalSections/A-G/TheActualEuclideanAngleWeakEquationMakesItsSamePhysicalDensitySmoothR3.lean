import C30RTod5TheActualTwoDimensionalAngularDriftEquationHasItsOwnSmoothLocalDensityFromItsOriginalWeakTestsR4
import C30RTod5TheRealProductAngularRoomSuppliesItsOwnActualEuclideanKillingAreaChartWithTheSameFourMetricSlotsR4
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ContDiff ENNReal
open Tod3.Recovery
noncomputable section
set_option autoImplicit false

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "P₂" => ℝ×ℝ

def c30rTod5EuclideanAngularDerivative (i : Fin 2) (f : E₂→ℝ) (x : E₂) : ℝ :=
  fderiv ℝ f x (knActualAngularAxis i)

def c30rTod5EuclideanAngularWeakOperator
    (a : Fin 2→Fin 2→E₂→ℝ) (b : Fin 2→E₂→ℝ) (p : E₂→ℝ) (x : E₂) : ℝ :=
  (∑ i,∑ j,c30rTod5EuclideanAngularDerivative i
      (fun y=>a i j y*c30rTod5EuclideanAngularDerivative j p y) x) -
  (∑ i,c30rTod5EuclideanAngularDerivative i p x*b i x)

private def nativeAngularVolumeEquiv : E₂ ≃ᵐ P₂ :=
  (MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α:=ℝ))

private theorem sameAngularAxesWrittenExactly (i : Fin 2) :
    c30rTod5ReadSameProductAngle (knActualAngularAxis i)=c30rTod5AngularLabelAxis i := by
  fin_cases i <;> rfl

private theorem sameAngularDerivativeOfWrittenTest
    (p : P₂→ℝ) (z : E₂) (h : DifferentiableAt ℝ p (c30rTod5ReadSameProductAngle z)) (i : Fin 2) :
    c30rTod5EuclideanAngularDerivative i (p∘c30rTod5ReadSameProductAngle) z =
      c30rTod5AngularLabelDerivative i p (c30rTod5ReadSameProductAngle z) := by
  let K := c30rTod5ReadSameProductAngle
  change fderiv ℝ (p∘K) z (knActualAngularAxis i)=fderiv ℝ p (K z) (c30rTod5AngularLabelAxis i)
  rw [(h.hasFDerivAt.comp z K.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,sameAngularAxesWrittenExactly]

/-- Physical angular tests prepared in the very same Euclidean LABEL chart
give local smoothing there. The temporary product-plane coordinates only
reindex the two Cartesian columns and their native Lebesgue measures. -/
theorem c30rTod5_the_same_euclidean_angular_weak_density_is_smooth_in_its_own_physical_label_chart
    (U : Opens E₂) (x : E₂) (xU : x∈U)
    (a : Fin 2→Fin 2→E₂→ℝ) (b : Fin 2→E₂→ℝ)
    (A : ∀ i j,ContDiff ℝ ∞ (a i j)) (B : ∀ i,ContDiff ℝ ∞ (b i))
    (sym : ∀ y∈U,∀ i j,a i j y=a j i y)
    (c : ℝ) (cp : 0<c) (c1 : c≤1)
    (ell : ∀ y∈U,∀ v : Fin 2→ℝ,c*(∑ i,v i^2)≤∑ i,∑ j,a i j y*v i*v j)
    (u : E₂→ℝ) (u2 : MemLp u 2 ((volume : Measure E₂).restrict U))
    (weak : ∀ p : E₂→ℝ,ContDiff ℝ ∞ p→HasCompactSupport p→tsupport p⊆U→
      (∫ y,c30rTod5EuclideanAngularWeakOperator a b p y*u y)=0) :
    ∃ W : Opens E₂,x∈W ∧ (W : Set E₂)⊆U ∧
      ∃ r : E₂→ℝ,ContDiffOn ℝ ∞ r W ∧ r=ᵐ[(volume : Measure E₂).restrict W] u := by
  let K := c30rTod5ReadSameProductAngle
  let J := c30rTod5WriteSameProductAngle
  let F := nativeAngularVolumeEquiv
  have KJ : ∀ z : P₂,K (J z)=z := c30rTod5_read_write_same_product_angle
  have JK : ∀ z : E₂,J (K z)=z := c30rTod5_write_read_same_product_angle
  have read (z : E₂) : F z=K z := rfl
  have write (w : P₂) : F.symm w=J w := by
    apply F.injective
    rw [F.apply_symm_apply,read,KJ]
  have fvol : MeasurePreserving F (volume : Measure E₂) (volume : Measure P₂) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)
  let V : Opens P₂ := ⟨J ⁻¹' (U : Set E₂),U.isOpen.preimage J.continuous⟩
  have kV (v : E₂) : K v∈V↔v∈U := by change J (K v)∈U↔v∈U; rw [JK]
  have wk (T : Opens P₂) :
      MeasurePreserving F ((volume : Measure E₂).restrict (K ⁻¹' (T:Set P₂))) ((volume : Measure P₂).restrict T) := by
    refine ⟨F.measurable,?_⟩
    ext s sm
    have h : (F ⁻¹' s)∩(K ⁻¹' (T : Set P₂))=F ⁻¹' (s∩(T : Set P₂)) := by
      ext y; simp only [mem_inter_iff,mem_preimage,read]
    rw [Measure.map_apply F.measurable sm,Measure.restrict_apply (sm.preimage F.measurable),
      Measure.restrict_apply sm,←fvol.map_eq,Measure.map_apply F.measurable (sm.inter T.isOpen.measurableSet),h]
  have vvol : MeasurePreserving F ((volume : Measure E₂).restrict U) ((volume : Measure P₂).restrict V) := by
    have eq : K ⁻¹' (V : Set P₂)=(U : Set E₂) := Set.ext kV
    simpa only [eq] using wk V
  let u' : P₂→ℝ := u∘J
  have u'2 : MemLp u' 2 ((volume : Measure P₂).restrict V) := by
    have h := u2.comp_measurePreserving vvol.symm
    simpa only [u',Function.comp_def,write] using h
  let a' (i j : Fin 2) : P₂→ℝ := a i j ∘ J
  let b' (i : Fin 2) : P₂→ℝ := b i ∘ J
  have a'S (i j : Fin 2) : ContDiff ℝ ∞ (a' i j) := (A i j).comp J.contDiff
  have b'S (i : Fin 2) : ContDiff ℝ ∞ (b' i) := (B i).comp J.contDiff
  have weak' (p : P₂→ℝ) (ps : ContDiff ℝ ∞ p) (pc : HasCompactSupport p)
      (pu : tsupport p⊆V) :
      (∫ w,(c30rTod5AngularLabelDivergence a' p w-c30rTod5AngularLabelDrift b' p w)*u' w)=0 := by
    let q : E₂→ℝ := p∘K
    have qs : ContDiff ℝ ∞ q := ps.comp K.contDiff
    have supp : tsupport q⊆K ⁻¹' tsupport p := by
      apply closure_minimal _ ((isClosed_tsupport p).preimage K.continuous)
      exact fun y Y=>subset_tsupport p (show K y∈Function.support p from Y)
    have cmp : IsCompact (J '' tsupport p) := pc.image J.continuous
    have qc : HasCompactSupport q := cmp.of_isClosed_subset (isClosed_tsupport q)
      (fun y Y=>⟨K y,supp Y,JK y⟩)
    have qu : tsupport q⊆U := fun y Y=>(kV y).mp (pu (supp Y))
    have d (i : Fin 2) (y : E₂) :
        c30rTod5EuclideanAngularDerivative i q y=c30rTod5AngularLabelDerivative i p (K y) :=
      sameAngularDerivativeOfWrittenTest p y (ps.differentiable (by simp) (K y)) i
    have row (i j : Fin 2) (y : E₂) :
        c30rTod5EuclideanAngularDerivative i
          (fun x=>a i j x*c30rTod5EuclideanAngularDerivative j q x) y=
        c30rTod5AngularLabelDerivative i (fun x=>a' i j x*c30rTod5AngularLabelDerivative j p x) (K y) := by
      let g : P₂→ℝ := fun x=>a' i j x*c30rTod5AngularLabelDerivative j p x
      have d' : ContDiff ℝ ∞ (fun x=>c30rTod5AngularLabelDerivative j p x) := by
        change ContDiff ℝ ∞ (fun x=>fderiv ℝ p x (c30rTod5AngularLabelAxis j))
        exact (ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
      have gs : ContDiff ℝ ∞ g := (a'S i j).mul d'
      have rewrite : (fun x=>a i j x*c30rTod5EuclideanAngularDerivative j q x)=(g∘K) := by
        funext x
        dsimp only [g,Function.comp_apply,a']
        rw [JK,d j]
      rw [rewrite]
      exact sameAngularDerivativeOfWrittenTest g y (gs.differentiable (by simp) (K y)) i
    have val (z : E₂) :
        c30rTod5EuclideanAngularWeakOperator a b q z*u z=
        (c30rTod5AngularLabelDivergence a' p (F z)-c30rTod5AngularLabelDrift b' p (F z))*u' (F z) := by
      rw [read]
      simp only [c30rTod5EuclideanAngularWeakOperator,c30rTod5AngularLabelDivergence,
        c30rTod5AngularLabelDrift,row]
      simp only [d,b',u',Function.comp_apply,JK]
    have eq := fvol.integral_comp' (fun w=>(c30rTod5AngularLabelDivergence a' p w-
      c30rTod5AngularLabelDrift b' p w)*u' w)
    rw [←eq]
    simpa only [←val] using weak q qs qc qu
  obtain ⟨W,X,S,r,rs,eq⟩ :=
    c30rTod5_the_original_two_dimensional_angular_weak_density_has_its_own_smooth_local_representative
      V (K x) ((kV x).mpr xU) a' b' a'S b'S (fun y Y=>sym (J y) Y)
      c cp c1 (fun y Y=>ell (J y) Y) u' u'2 weak'
  let Z : Opens E₂ := ⟨K ⁻¹' (W : Set P₂),W.isOpen.preimage K.continuous⟩
  refine ⟨Z,X,fun y Y=>(kV y).mp (S Y),r∘K,rs.comp K.contDiff.contDiffOn (fun _ h=>h),?_⟩
  have ae := (wk W).quasiMeasurePreserving.ae_eq_comp eq
  change r∘K=ᵐ[(volume : Measure E₂).restrict (K ⁻¹' (W : Set P₂))] u
  filter_upwards [ae] with z hz
  change r (F z)=u (J (F z)) at hz
  simpa only [Function.comp_apply,read,JK] using hz

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_euclidean_angular_weak_density_is_smooth_in_its_own_physical_label_chart
