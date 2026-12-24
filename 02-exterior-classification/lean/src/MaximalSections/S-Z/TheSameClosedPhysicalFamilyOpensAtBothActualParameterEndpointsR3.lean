import C30RTod5TheActualSharpHolderBranchPreservesStrictContactOnItsWholeOriginalCompactCoreR4

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology BoundedContinuousFunction ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem c30rTod5_actual_closed_parameter_chart
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1) (s : Icc δ (1:ℝ)) :
    ∃ (ρ : ℝ→ℝ) (χ : Icc δ (1:ℝ)→ℝ) (e : ℝ),
      0<e ∧ ContDiff ℝ ∞ ρ ∧ Continuous χ ∧ ρ 0=s.val ∧ χ s=0 ∧
      (∀ t,ρ (χ t)=t.val) ∧ MapsTo ρ (Ioo (0-e) (0+e)) (Icc δ 1) := by
  let e := (1-δ)/2
  have ep : 0<e := by dsimp only [e]; linarith only [δ₁]
  have eb : e≤1 := by dsimp only [e]; linarith only [δ₀]
  have bnd (h : ℝ) (H : h∈Ioo ((0:ℝ)-e) (0+e)) : h^2<1-δ := by
    have a : |h|<e := abs_lt.mpr (by simpa only [mem_Ioo,zero_sub,zero_add] using H)
    have b : h^2<e^2 := sq_lt_sq.mpr (by rwa [abs_of_pos ep])
    have c : e^2≤e := by
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left eb ep.le
    exact (b.trans_le c).trans (by dsimp only [e]; linarith only [δ₁])
  by_cases hδ : s.val=δ
  · let ρ : ℝ→ℝ := fun h=>δ+h^2
    let χ : Icc δ (1:ℝ)→ℝ := fun t=>Real.sqrt (t.val-δ)
    refine ⟨ρ,χ,e,ep,contDiff_const.add (contDiff_id.pow 2),
      Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const),?_,?_,?_,?_⟩
    · change δ+(0:ℝ)^2=s.val
      rw [hδ]; ring
    · change Real.sqrt (s.val-δ)=0
      rw [hδ,sub_self,Real.sqrt_zero]
    · intro t
      change δ+(Real.sqrt (t.val-δ))^2=t.val
      rw [Real.sq_sqrt (sub_nonneg.mpr t.property.1)]
      ring
    · intro h H
      refine ⟨le_add_of_nonneg_right (sq_nonneg h),?_⟩
      change δ+h^2≤1
      linarith only [bnd h H]
  by_cases h₁ : s.val=1
  · let ρ : ℝ→ℝ := fun h=>1-h^2
    let χ : Icc δ (1:ℝ)→ℝ := fun t=>Real.sqrt (1-t.val)
    refine ⟨ρ,χ,e,ep,contDiff_const.sub (contDiff_id.pow 2),
      Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val),?_,?_,?_,?_⟩
    · change 1-(0:ℝ)^2=s.val
      rw [h₁]; ring
    · change Real.sqrt (1-s.val)=0
      rw [h₁,sub_self,Real.sqrt_zero]
    · intro t
      change 1-(Real.sqrt (1-t.val))^2=t.val
      rw [Real.sq_sqrt (sub_nonneg.mpr t.property.2)]
      ring
    · intro h H
      refine ⟨?_,sub_le_self _ (sq_nonneg h)⟩
      change δ≤1-h^2
      linarith only [bnd h H]
  let d := min (s.val-δ) (1-s.val)
  have dp : 0<d := lt_min (sub_pos.mpr (lt_of_le_of_ne s.property.1 (Ne.symm hδ)))
    (sub_pos.mpr (lt_of_le_of_ne s.property.2 h₁))
  let ρ : ℝ→ℝ := fun h=>s.val+h
  let χ : Icc δ (1:ℝ)→ℝ := fun t=>t.val-s.val
  refine ⟨ρ,χ,d,dp,contDiff_const.add contDiff_id,continuous_subtype_val.sub continuous_const,
    add_zero _,sub_self _,?_,?_⟩
  · intro t
    change s.val+(t.val-s.val)=t.val
    ring
  · intro x X
    have H : -d<x ∧ x<d := by simpa only [mem_Ioo,zero_sub,zero_add] using X
    have atL : d≤s.val-δ := min_le_left _ _
    have atR : d≤1-s.val := min_le_right _ _
    exact ⟨by change δ≤s.val+x; linarith only [H.1,atL],
      by change s.val+x≤1; linarith only [H.2,atR]⟩

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The parameter of the SAME physical stationary four-tensor
can be read through a smooth local scalar map without changing
any reference measure, chosen spatial chart, or physical height. -/
def C30RTod5ActualSameFillingSharpFamily.readParameter
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A) (ρ : ℝ→ℝ) :
    C30RTod5ActualSameFillingSharpFamily A where
  G := fun t=>F.G (ρ t)
  smooth := fun t=>F.smooth (ρ t)
  negative := fun t=>F.negative (ρ t)
  symmetric := fun t=>F.symmetric (ρ t)
  transition := F.transition
  sameMetric := fun t=>F.sameMetric (ρ t)

theorem C30RTod5ActualSameFillingSharpFamily.readParameter_same_native
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A) (ρ : ℝ→ℝ) (t : ℝ) :
    (F.readParameter ρ).nativeSharp t=F.nativeSharp (ρ t) := rfl

theorem C30RTod5ActualSameFillingSharpFamily.readParameter_same_zero
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A) (ρ : ℝ→ℝ)
    (x₀ : B) (t : ℝ) (u : B→ᵇℝ) :
    C30RTod5ActualNormalizedSharpZero (F.readParameter ρ) x₀ t u ↔
      C30RTod5ActualNormalizedSharpZero F x₀ (ρ t) u := Iff.rfl

theorem C30RTod5ActualSameFillingSharpFamily.readParameter_same_gap
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A) (ρ : ℝ→ℝ)
    (L : ℝ→B→ℝ) (t : ℝ) (u : B→ℝ) (x : B) :
    c30rTod5ReadParameterSharpContactGap (F.readParameter ρ) (L∘ρ) ρ t u x=
      c30rTod5NativeSharpContactGap F L (ρ t) u x := rfl

/-- Relative openness including both physical endpoints. In the
interior use a translated parameter. At either endpoint its signed
quadratic parameter runs only inside the given physical family,
and the square-root readback is continuous on the true interval.
Thus the Banach openness theorem never assumes an extension of
the filled metric through s=1 or changes the physical weights. -/
theorem c30rTod5_the_same_closed_parameter_filling_has_its_true_relative_open_positive_gap_branch
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (F : C30RTod5ActualSameFillingSharpFamily A) (L : ℝ→B→ℝ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ t∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G t p y) a b=graphMinkowskiPair (J a) (J b))
    (x₀ : B) (K V : Set B) (Kc : IsCompact K) (Vo : IsOpen V) (KV : K⊆V)
    (Lc : ContinuousOn (fun z : ℝ×B=>L z.1 z.2) (Icc δ (1:ℝ)×ˢV))
    (Lp : ∀ t∈Icc δ (1:ℝ),∀ x∈K,0<L t x)
    (s : Icc δ (1:ℝ)) (u : B→ᵇℝ)
    (U : C30RTod5ActualNormalizedSharpZero F x₀ s.val u)
    (base : ∀ x∈K,0<c30rTod5NativeSharpContactGap F L s.val u x) :
    ∀ᶠ t in 𝓝 s,∃ v,C30RTod5ActualNormalizedSharpZero F x₀ t.val v ∧
      ∀ x∈K,0<c30rTod5NativeSharpContactGap F L t.val v x := by
  obtain ⟨ρ,χ,e,ep,hρ,cχ,read0,χ0,back,maps⟩ :=
    c30rTod5_actual_closed_parameter_chart δ δ₀ δ₁ s
  let F' := F.readParameter ρ
  let J := Ioo ((0:ℝ)-e) (0+e)
  have jC (p : B) (a b : Ix4) :
      ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F'.G z.1 p z.2 a b)
        (J×ˢ(A.chart p).target) :=
    (joint p a b).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ Z=>⟨maps Z.1,Z.2⟩)
  have lo (t : ℝ) (T : t∈J) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ∃ D : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F'.G t p y) a b=graphMinkowskiPair (D a) (D b) :=
    Lor (ρ t) (maps T) p y Y
  have Lc' (x : B) (X : x∈K) :
      ContinuousAt (fun z : ℝ×B=>(L∘ρ) z.1 z.2) (0,x) := by
    have C : Continuous (fun z : ℝ×B=>(ρ z.1,z.2)) :=
      (hρ.continuous.comp continuous_fst).prodMk continuous_snd
    have near : (0,x)∈J×ˢV := ⟨⟨by dsimp [J]; linarith only [ep],
      by dsimp [J]; linarith only [ep]⟩,KV X⟩
    exact (Lc.comp C.continuousOn (fun _ Z=>⟨maps Z.1,Z.2⟩)).continuousAt
      ((isOpen_Ioo.prod Vo).mem_nhds near)
  have Lp' (x : B) (X : x∈K) : 0<(L∘ρ) 0 x := by
    change 0<L (ρ 0) x
    rw [read0]
    exact Lp s.val s.property x X
  have Up : C30RTod5ActualNormalizedSharpZero F' x₀ 0 u := by
    rw [F.readParameter_same_zero,read0]
    exact U
  have base' (x : B) (X : x∈K) :
      0<c30rTod5ReadParameterSharpContactGap F' (L∘ρ) ρ 0 u x := by
    rw [F.readParameter_same_gap,read0]
    exact base x X
  have open' := c30rTod5_open_step_of_the_original_compact_positive_gap_family
    A F' (L∘ρ) he hq ρ 0 e hρ.continuous.continuousAt ep jC lo x₀ u Up K Kc Lc' Lp' base'
  have χlim : Tendsto χ (𝓝 s) (𝓝 0) := by
    rw [←χ0]
    exact cχ.continuousAt
  filter_upwards [χlim.eventually open'] with t T
  obtain ⟨v,vz,vg⟩ := T
  refine ⟨v,?_,?_⟩
  · rwa [F.readParameter_same_zero,back t] at vz
  · intro x X
    have E := vg x X
    rwa [F.readParameter_same_gap,back t] at E

#print axioms c30rTod5_the_same_closed_parameter_filling_has_its_true_relative_open_positive_gap_branch
end
end EMClassification.Tod4
