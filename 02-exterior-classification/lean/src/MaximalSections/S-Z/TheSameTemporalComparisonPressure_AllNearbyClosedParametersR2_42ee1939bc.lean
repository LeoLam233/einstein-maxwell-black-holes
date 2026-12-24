import C30RTod5TheFixedActualComparisonHeightReadsTheSameTemporalPressureInEveryPhysicalChartR2
import C30RTod5OneFixedActualSharpComparisonGraphPaysTheEntireCompactTiltReserveR2
import Mathlib.Topology.Maps.Proper.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

/-- A fixed actual height has one continuous centered comparison
pressure, jointly in the closed physical parameter and the physical
orbit point. At a moved point the written centre need not be the old
chart, so continuity uses the exact conormal change, not continuity
of a choice of centred charts. -/
theorem c30rTod5_the_fixed_height_pressure_is_jointly_continuous_on_the_original_closed_parameter_and_orbit_base
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (w : B→ℝ)
    (wS : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target) :
    Continuous (fun z : Icc δ (1:ℝ)×B=>
      actualFillingCenteredNativePressure A (F.nativeSharp z.1.val) 0 z.2 (w∘(A.chart z.2).symm)) := by
  let b (z : Icc δ (1:ℝ)×B) :=
    actualFillingCenteredNativePressure A (F.nativeSharp z.1.val) 0 z.2 (w∘(A.chart z.2).symm)
  change Continuous b
  rw [continuous_iff_continuousAt]
  intro z₀
  let p := z₀.2
  let e := A.chart p
  let D := Icc δ (1:ℝ)×ˢe.target
  let f := w∘e.symm
  let q (y : SpaceModel) := actualFillingTimeGraphConormal (fun i=>fderiv ℝ f y (endUnitAxis i))
  let G (z : ℝ×SpaceModel) := F.G z.1 p z.2
  let Q (z : ℝ×SpaceModel) := -(q z.2 ⬝ᵥ ((G z)⁻¹ *ᵥ q z.2))
  have inv (i j : Ix4) : ContinuousOn (fun z=>(G z)⁻¹ i j) D :=
    (actualMatrix_inverse_coefficient_contDiffOn D G (joint p)
      (fun z Z=>(F.negative z.1 p z.2 Z.2).ne) i j).continuousOn
  have df : ContinuousOn (fderiv ℝ f) e.target :=
    ((wS p).fderiv_of_isOpen e.open_target (m:=1) (by norm_num)).continuousOn
  have cov (i : Ix4) : ContinuousOn (fun z : ℝ×SpaceModel=>q z.2 i) D := by
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuousOn_const
    · have h : ContinuousOn (fun y=>-(fderiv ℝ f y (endUnitAxis j))) e.target :=
        (df.clm_apply continuousOn_const).neg
      exact h.comp continuous_snd.continuousOn (fun _ Z=>Z.2)
  have Qc : ContinuousOn Q D := by
    simp only [Q,dotProduct,Matrix.mulVec]
    exact (continuousOn_finset_sum _ (fun i _=>(cov i).mul
      (continuousOn_finset_sum _ (fun j _=>(inv i j).mul (cov j))))).neg
  let O : Set (Icc δ (1:ℝ)×B) := univ×ˢe.source
  have Oo : IsOpen O := isOpen_univ.prod e.open_source
  have zsrc : z₀∈O := ⟨mem_univ _,A.memSource p⟩
  let J (z : Icc δ (1:ℝ)×B) : ℝ×SpaceModel := (z.1.val,e z.2)
  have Jc : ContinuousOn J O :=
    ((continuous_subtype_val.comp continuous_fst).continuousOn).prodMk
      (e.continuousOn.comp continuous_snd.continuousOn (fun _ Z=>Z.2))
  have JC : ContinuousAt (Q∘J) z₀ :=
    (Qc.comp Jc (fun z Z=>⟨z.1.property,e.map_source Z.2⟩)).continuousAt (Oo.mem_nhds zsrc)
  apply JC.congr_of_eventuallyEq
  filter_upwards [Oo.mem_nhds zsrc] with z Z
  let y := e z.2
  let x := actualAxisRepack.symm ((0:ℝ),y)
  let θ := c30rTod5TrueComparisonClock f 0
  let g := (F.nativeSharp z.1.val).metricAt 0 p
  have Y : y∈e.target := e.map_source Z.2
  have eq : e.symm y=z.2 := e.left_inv Z.2
  have E := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A (F.nativeSharp z.1.val) 0 w wS p y Y 0 0
  change graphActualClockSquare g θ x=
    actualFillingCenteredNativePressure A (F.nativeSharp z.1.val) 0 (e.symm y) (w∘(A.chart (e.symm y)).symm) at E
  rw [eq] at E
  have X : (actualAxisRepack x).2=y := by
    simp only [x,ContinuousLinearEquiv.apply_symm_apply]
  have d : DifferentiableAt ℝ f (actualAxisRepack x).2 := by
    rw [X]
    exact ((wS p).contDiffAt (e.open_target.mem_nhds Y)).differentiableAt (by simp)
  have c : graphActualClockCovector θ x=q y := by
    have k := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height f 0 x d
    change graphActualClockCovector θ x=
      actualFillingTimeGraphConormal (fun i=>fderiv ℝ f (actualAxisRepack x).2 (endUnitAxis i)) at k
    rw [X] at k
    exact k
  have gE : g x=G (J z) := F.nativeSharpReadsAllOriginalMetricSlots z.1.val 0 p y
  have qE : graphActualClockSquare g θ x=Q (J z) := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [c,gE]
    rfl
  exact E.symm.trans qE

/-- For the same closed physical parameter band, comparison pressure
on the compactly retained true points extends to one open physical
buffer for a smaller parameter neighborhood.  Compactness is used
only in the parameter direction; it does not supply a new time
coordinate or replace the actual comparison height. -/
theorem c30rTod5_positive_pressure_on_the_same_retained_core_opens_one_common_true_spatial_buffer
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (w : B→ℝ) (wS : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (s : Icc δ (1:ℝ)) (K : Set B) (ε d : ℝ) (dε : d<ε)
    (pos : ∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈K,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm)) :
    ∃ V : Set B,IsOpen V ∧ K⊆V ∧ ∀ r∈Icc δ (1:ℝ),|r-s.val|<d→
      ∀ x∈V,0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm) := by
  let I := Icc δ (1:ℝ)
  let J : Set I := {r : I | |r.val-s.val|≤d}
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have Jclosed : IsClosed J := isClosed_le
    (continuous_subtype_val.sub continuous_const).abs continuous_const
  letI : CompactSpace J := isCompact_iff_compactSpace.mp Jclosed.isCompact
  let g (z : I×B) := actualFillingCenteredNativePressure A
    (F.nativeSharp z.1.val) 0 z.2 (w∘(A.chart z.2).symm)
  have gc : Continuous g :=
    c30rTod5_the_fixed_height_pressure_is_jointly_continuous_on_the_original_closed_parameter_and_orbit_base
      A F δ joint w wS
  let h (z : J×B) := g (z.1.val,z.2)
  have hc : Continuous h :=
    gc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let V : Set B := (Prod.snd '' {z : J×B|h z≤0})ᶜ
  have Vopen : IsOpen V :=
    (isClosedMap_snd_of_compactSpace {z : J×B|h z≤0} (isClosed_le hc continuous_const)).isOpen_compl
  refine ⟨V,Vopen,?_,?_⟩
  · intro x X H
    obtain ⟨⟨r,x'⟩,H₁,⟨⟩⟩ := H
    have near : |r.val.val-s.val|<ε := r.property.trans_lt dε
    exact (not_lt_of_ge H₁) (pos r.val.val r.val.property near x' X)
  · intro r R nr x X
    let z : J := ⟨⟨r,R⟩,nr.le⟩
    by_contra! H
    exact X ⟨(z,x),H,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_fixed_height_pressure_is_jointly_continuous_on_the_original_closed_parameter_and_orbit_base
#print axioms EMClassification.Tod4.c30rTod5_positive_pressure_on_the_same_retained_core_opens_one_common_true_spatial_buffer