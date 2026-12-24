import integration_tod3.SpinActualGrowingWeightedAnnuli
import integration_tod3.SpinActualMarkedRegularizationWeight
import integration_tod3.SpinActualMarkedGrowingSeedConstruction
import integration_tod3.SpinActualMarkedGrowingNativeDiracReceipt

/-! C30R permits logarithms in the exterior Dirac source estimate.
Any strictly positive exponential rate in the true cylindrical
coordinate pays the original inverse-square weight. The genuine
compact core and the zero complement of the original seed's
support complete the actual physical (L^2) input to density. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford SpinWeak
open scoped Topology ContDiff Manifold NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem actual_growing_fractional_exponential_shell_series (k : ℝ) (k₀ : 0<k) :
    Summable (fun n : ℕ=>((n:ℝ)+2)^2*Real.exp (-(2*k)*(n:ℝ))) := by
  have S₂ := Real.summable_pow_mul_exp_neg_nat_mul 2 (r:=2*k) (by positivity)
  have S₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 (r:=2*k) (by positivity)
  have S₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 (r:=2*k) (by positivity)
  refine ((S₂.add (S₁.mul_left 4)).add (S₀.mul_left 4)).congr ?_
  intro n
  ring

theorem actual_growing_weighted_Dirac_source_fractional_annuli
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s d weight : X→ℝ) (sm : Measurable s) (dm : AEStronglyMeasurable d μ)
    (k C Vol : ℝ) (k₀ : 0<k) (C₀ : 0≤C) (w : ∀ x,weight x=((1+s x)^2)⁻¹)
    (s₀ : ∀ x,0≤s x) (d₀ : ∀ x,0≤d x) (d1 : ∀ x,d x≤C*Real.exp (-k*s x))
    (volume : ∀ n : ℕ,μ (s ⁻¹' Ico (n:ℝ) ((n:ℝ)+1))≤ENNReal.ofReal Vol) :
    Integrable (fun x=>(weight x)⁻¹*(d x)^2) μ := by
  let K (n : ℕ) := s ⁻¹' Ico (n:ℝ) ((n:ℝ)+1)
  let b (n : ℕ) : ℝ := C ^ 2 * ((n:ℝ)+2) ^ 2 * Real.exp (-(2*k)*(n:ℝ))
  have Km (n : ℕ) : MeasurableSet (K n) := sm measurableSet_Ico
  have Ku : (⋃ n,K n)=univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌊s x⌋₊,?_⟩
    exact ⟨Nat.floor_le (s₀ x),Nat.lt_floor_add_one (s x)⟩
  have f : AEStronglyMeasurable (fun x=>(weight x)⁻¹*(d x)^2) μ := by
    simp only [w,inv_inv]
    exact ((measurable_const.add sm).aestronglyMeasurable.pow 2).mul (dm.pow 2)
  have fn : ∀ x,0≤(weight x)⁻¹*(d x)^2 := by intro x; rw [w,inv_inv]; positivity
  have est (n : ℕ) (x : X) (hx : x∈K n) : (weight x)⁻¹*(d x)^2≤b n := by
    have N : (n:ℝ)≤s x ∧ s x<(n:ℝ)+1 := hx
    have W : (1+s x)^2≤((n:ℝ)+2)^2 :=
      pow_le_pow_left₀ (by linarith only [s₀ x]) (by linarith only [N.2]) 2
    have R : Real.exp (-k*s x)≤Real.exp (-k*(n:ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left N.1 (neg_nonpos.mpr k₀.le))
    have H : (d x)^2≤(C*Real.exp (-k*(n:ℝ)))^2 :=
      pow_le_pow_left₀ (d₀ x) ((d1 x).trans (mul_le_mul_of_nonneg_left R C₀)) 2
    rw [w,inv_inv]
    refine (mul_le_mul W H (sq_nonneg _) (sq_nonneg _)).trans ?_
    have E : (Real.exp (-k*(n:ℝ)))^2=Real.exp (-(2*k)*(n:ℝ)) := by rw [←Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow,E]
    unfold b
    apply le_of_eq
    ring
  apply actual_tail_annular_summable_budget μ _ f fn K Km Ku b (fun _=>Vol) (fun _=>by positivity) volume est
  have H := ((actual_growing_fractional_exponential_shell_series k k₀).mul_left (C * C)).mul_right Vol
  convert H using 1
  funext n
  unfold b
  ring


variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_growing_same_section_dirac_inverse_weight
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B : ActualSpinBorelPartition A)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ) (i : I)
    (support : F.sectionSupport ψ⊆D.tail i)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (k R C : ℝ) (k₀ : 0<k) (R₂ : 2≤R) (C₀ : 0≤C)
    (tail : ∀ x∈D.tail i,R<D.height x→
      Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))≤C*Real.exp (-k*D.height x))
    (Vol : ℝ)
    (endVolume : ∀ (i : I) (n : ℕ),
      A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal Vol) :
    MemLp (B.readHilbert F (F.physicalDirac ψ)) 2
      (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)) := by
  let q := F.physicalDirac ψ
  let d := fun x=>Real.sqrt (F.squaredNorm (q x))
  let s := D.height
  let U := {x : M|s x≤R}
  have qc := F.physicalDirac_preserves_actual_smoothness Ψ smooth
  have cS : Continuous d := Real.continuous_sqrt.comp
    (F.physical_squaredNorm_continuous_from_native_tests q (fun p a=>(qc p a).continuousOn))
  have Uk : IsCompact U := by
    change IsCompact {x | D.height x≤R}
    rw [D.height_actual_sublevel R R₂]
    exact D.core R R₂
  obtain ⟨K,KB⟩ := (Uk.image cS).bddAbove
  let K' := max C (max K 0)
  let c := K'*Real.exp (k*R)
  have K₀ : 0≤K' := (le_max_right _ _).trans (le_max_right _ _)
  have Cb : ∀ x,d x≤c*Real.exp (-k*s x) := by
    intro x
    rw [show c*Real.exp (-k*s x)=K'*Real.exp (k*(R-s x)) by
      unfold c; rw [mul_assoc,←Real.exp_add]; congr 2; ring]
    by_cases hs : s x≤R
    · have dp : d x≤K' := (KB (show d x∈d '' U from ⟨x,hs,rfl⟩)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
      have e : 1≤Real.exp (k*(R-s x)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg k₀.le (sub_nonneg.mpr hs))
      exact dp.trans (le_mul_of_one_le_right K₀ e)
    · by_cases hx : x∈D.tail i
      · have P := tail x hx (lt_of_not_ge hs)
        rw [show K'*Real.exp (k*(R-s x))=(K'*Real.exp (k*R))*Real.exp (-k*s x) by
          rw [mul_assoc,←Real.exp_add]; congr 2; ring]
        have e : 1≤Real.exp (k*R) :=
          Real.one_le_exp_iff.mpr (mul_nonneg k₀.le (by linarith only [R₂]))
        exact P.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
          (le_mul_of_one_le_right K₀ e)) (Real.exp_nonneg _))
      · have off : x∉F.sectionSupport q := fun h=>hx (support (F.physicalDirac_does_not_expand_support ψ h))
        have z : q x=F.realZero x := not_ne_iff.mp (fun H=>off (subset_closure H))
        unfold d
        rw [z,F.squaredNorm_realZero,Real.sqrt_zero]
        positivity
  let _ : IsLocallyFiniteMeasure A.volume := A.volume_locallyFinite
  obtain ⟨Bvol,_Bvol₀,Bslab⟩ := D.actual_unit_height_slabs_of_same_marked_ends A.volume Vol endVolume
  have X := actual_growing_weighted_Dirac_source_fractional_annuli A.volume s d
    (fun x=>(D.markedWeight x:ℝ)) D.height_smooth.continuous.measurable cS.aestronglyMeasurable
    k c Bvol k₀ (by unfold c; positivity) (fun _=>rfl) D.height_nonnegative
    (fun _=>Real.sqrt_nonneg _) Cb (fun n=>(measure_mono (preimage_mono Ico_subset_Icc_self)).trans (Bslab n))
  have J : (fun x=>((D.markedWeight x:ℝ)⁻¹)*(d x)^2)=
      (fun x=>((D.markedWeight x:ℝ)⁻¹)*F.squaredNorm (F.physicalDirac ψ x)) := by
    funext x
    unfold d q
    rw [Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative _)]
  rw [J] at X
  exact actual_marked_weighted_ordinary_norm_from_integrable_real_square F B ψ Ψ smooth
    D.markedWeight D.markedWeight_continuous.measurable X

#print axioms actual_growing_fractional_exponential_shell_series
#print axioms actual_growing_weighted_Dirac_source_fractional_annuli
#print axioms ActualSpinEndHeightCover.actual_growing_same_section_dirac_inverse_weight
end
end EMClassification.Tod3.SpinEnd